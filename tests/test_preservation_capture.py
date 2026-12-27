"""Regression tests for actual Clang AST capture."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import SourceContext, function_cursors, inventory
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.preservation import ast
from cpp_contracts.preservation.generate import AstModel, Unsupported

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class CaptureTests(unittest.TestCase):
    def test_nested_call_arguments_are_captured_once_per_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "nested.cc"
            path.write_text("""
                #define VALUES 1u, 2u
                unsigned combine(unsigned, unsigned);
                unsigned selected() { return combine(combine(VALUES), 3u); }
            """)
            clang = ast.IRClang()
            source = ast.SourceContext(path.parent, (".",))
            with clang.parse(path, ["-std=c++23"]) as tu:
                cursor, = (c for c, _ in ast.function_cursors(clang, tu, source) if clang.isCursorDefinition(c))
                with patch.object(clang, "integer", wraps=clang.integer) as integer, \
                        patch.object(clang, "Cursor_getArgument", wraps=clang.Cursor_getArgument) as argument:
                    first = ast._tree(clang, source, cursor)
                    self.assertEqual(integer.call_count, 3)
                    self.assertEqual(argument.call_count, 4)
                    second = ast._tree(clang, source, cursor)
                    self.assertEqual(integer.call_count, 6)
        self.assertEqual(first, second)
        outer = first["children"][0]["children"][0]["children"][0]
        inner, last = outer["arguments"]
        self.assertEqual(outer["children"][1:], [inner, last])
        self.assertEqual(inner["children"][1:], inner["arguments"])
        # The two distinct literals have the same macro expansion extent.
        self.assertEqual(inner["arguments"][0]["source"], inner["arguments"][1]["source"])
        self.assertEqual([arg["literal"] for arg in inner["arguments"]], [1, 2])
        self.assertEqual(last["literal"], 3)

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

    def test_independent_state_model_rejects_actual_non_automatic_locals_and_unsequenced_effects(self):
        from cpp_contracts.preservation.state import AstState
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "storage.cc").write_text("""
                unsigned static_local(unsigned x) { static unsigned s = 1u; return s + x; }
                unsigned tls_local(unsigned x) { thread_local unsigned t = 1u; return t + x; }
                unsigned unsequenced_sum(unsigned x) { return (x = 1u) + x; }
                unsigned sequenced_logic(unsigned x) { bool ok = (x = 1u) && x; return ok ? x : 0u; }
            """)
            database = root / "compile_commands.json"
            database.write_text(json.dumps([{"directory": str(root), "file": "storage.cc",
                                             "arguments": ["clang++", "-c", "storage.cc"]}]))
            script = """import json,sys
from cpp_contracts.preservation.ast import capture
print(json.dumps(capture(*sys.argv[1:],selected_profiles=['c++23-dev'])))
"""
            process = subprocess.run([sys.executable, "-X", "faulthandler", "-c", script, str(root), str(database),
                str(ENVIRONMENT / "profiles.json"), str(ENVIRONMENT / "toolchain.lock.json")], capture_output=True, text=True, timeout=60)
            self.assertEqual(process.returncode, 0, process.stderr)
            report = json.loads(process.stdout)
            names = {f["id"]: f["qualified_name"] for f in report["inventory"]["profiles"][0]["functions"]}
            observations = {names[o["target_id"]]: o for o in report["profiles"][0]["observations"]}
            for name in ("static_local", "tls_local"):
                with self.subTest(name=name), self.assertRaisesRegex(Unsupported, "automatic"):
                    AstState(observations[name])
            with self.assertRaisesRegex(Unsupported, "evaluation orders"):
                AstState(observations["unsequenced_sum"])
            self.assertTrue(AstState(observations["sequenced_logic"]).program)


class TargetCaptureTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.inputs = (self.root, self.root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                       ENVIRONMENT / "toolchain.lock.json")

    def database(self, *files):
        self.inputs[1].write_text(json.dumps([{"directory": str(self.root), "file": name,
            "arguments": ["clang++", "-c", name]} for name in files]))

    def test_tree_keeps_exact_spellings_without_per_token_locations(self):
        path = self.root / "tokens.cc"
        path.write_text("#define STEP 1u\nunsigned f(unsigned x) { return x /* increment */ + STEP; }\n")
        clang = IRClang()
        source = SourceContext(self.root, (".",))
        with clang.parse(path, ["-std=c++23"]) as tu:
            (cursor, _), = function_cursors(clang, tu, source)
            with patch.object(clang, "token_spellings", lambda c: [t["spelling"] for t in clang.tokens(c)]):
                expected = ast._tree(clang, source, cursor)
            with patch.object(clang, "getTokenKind", wraps=clang.getTokenKind) as kind, \
                    patch.object(clang, "getTokenLocation", wraps=clang.getTokenLocation) as location:
                self.assertEqual(ast._tree(clang, source, cursor), expected)
                kind.assert_not_called()
                location.assert_not_called()

    def test_spelling_failure_propagates_and_releases_tokens(self):
        path = self.root / "tokens.cc"
        path.write_text("unsigned f() { return 1u; }\n")
        clang = IRClang()
        with clang.parse(path, ["-std=c++23"]) as tu:
            (cursor, _), = function_cursors(clang, tu, SourceContext(self.root, (".",)))
            with patch.object(clang, "getTokenSpelling", side_effect=ValueError("bad spelling")), \
                    patch.object(clang, "disposeTokens", wraps=clang.disposeTokens) as dispose:
                with self.assertRaisesRegex(ValueError, "bad spelling"):
                    clang.token_spellings(cursor)
                dispose.assert_called_once()

    def test_target_keeps_each_header_context_and_checks_unrelated_buffers(self):
        (self.root / "shared.hpp").write_text("""
            inline unsigned helper() { return 1u; }
            struct Item { unsigned n = helper(); ~Item() {} };
            inline unsigned selected() { Item item; return item.n; }
        """)
        for name in ("a.cc", "b.cc"):
            (self.root / name).write_text('#include "shared.hpp"\n')
        sibling = self.root / "other.cc"
        sibling.write_text("unsigned other() { return 0u; }")
        self.database("a.cc", "other.cc", "b.cc")
        profiles = ["c++23-dev", "c++23-debug"]
        full = ast.capture(*self.inputs, selected_profiles=profiles)
        functions = {f["qualified_name"]: f["id"] for f in full["inventory"]["profiles"][0]["functions"]}
        target = profiles[0], functions["selected"]
        expected = [o for o in full["profiles"][0]["observations"] if o["target_id"] == target[1]]
        self.assertTrue(full["profiles"][1]["observations"])
        self.assertEqual(len(expected), 2)
        for observation in expected:
            self.assertIn(functions["helper"], observation["definitions"])
            self.assertIn(functions["Item::~Item"], observation["definitions"])
            self.assertTrue(observation["records"])
            for buffer in observation["parsed_buffers"]:
                self.assertEqual(base64.b64decode(buffer["base64"]), (self.root / buffer["path"]).read_bytes())
        with patch.object(ast, "base64", wraps=base64) as codec:
            report = ast._capture(target, *self.inputs, selected_profiles=profiles)
        self.assertEqual(report["profiles"][0]["observations"], expected)
        self.assertFalse(report["profiles"][1]["observations"])
        self.assertEqual(codec.b64encode.call_count, sum(len(o["parsed_buffers"]) for o in expected))
        codec.b64decode.assert_not_called()

        spellings = IRClang.token_spellings
        def reject_sibling(clang, cursor):
            tokens = spellings(clang, cursor)
            if "other" in tokens:
                raise ValueError("unrelated definition failed")
            return tokens

        with patch.object(ast, "inventory", return_value=full["inventory"]), \
                patch.object(IRClang, "token_spellings", reject_sibling), \
                self.assertRaisesRegex(ValueError, "unrelated definition failed"):
            ast._capture(target, *self.inputs, selected_profiles=profiles)

        sibling.write_text("unsigned other() { return 1u; }")
        with patch.object(ast, "inventory", return_value=full["inventory"]), \
                self.assertRaisesRegex(ValueError, "parsed buffers changed after inventory"):
            ast._capture(target, *self.inputs, selected_profiles=profiles)

    def test_duplicate_definitions_rejected_before_selecting_closure_roots(self):
        tree = {"type": {}, "children": []}
        selected, other = ({"target_id": name, "tree": tree} for name in ("selected", "other"))
        target = "p", "selected"
        with self.assertRaisesRegex(ValueError, "duplicate actual callable definitions"):
            ast._with_closure([selected, other, other], {}, "p", target)
        ast._with_closure([selected, other], {}, "p", target)
        self.assertIn("definitions", selected)
        self.assertNotIn("definitions", other)

    def test_builtin_receipts_keep_descriptors_for_sibling_functions(self):
        from cpp_contracts.preservation.builtin import retain_receipts
        shutil.copyfile(Path(__file__).parent / "fixtures/lifetime-builtin/src/cases.cc", self.root / "cases.cc")
        self.database("cases.cc")
        profile = "c++23-dev"
        functions = inventory(*self.inputs, selected_profiles=[profile])["profiles"][0]["functions"]
        builtins = tuple(sorted({r["id"] for f in functions for r in f["references"] if r.get("external")}))
        selected = next(f["id"] for f in functions if f["qualified_name"].endswith("::ordinary"))
        receipts = []
        report = ast._capture((profile, selected), *self.inputs, selected_profiles=[profile],
                              builtin_targets=builtins, builtin_receipts=receipts)
        self.assertTrue(receipts)
        self.assertTrue(any(o["native_builtin_calls"] and o["target_id"] != selected
                            for o in report["profiles"][0]["observations"]))
        retain_receipts(self.root, "receipts.json.gz", [receipts], report)
