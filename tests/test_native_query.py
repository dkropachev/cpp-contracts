"""The shared native transaction carries observations, never endpoint guesses."""

import copy
import hashlib
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import SourceContext, canonical_identity, capture_query, function_cursors
from cpp_contracts.inventory.clang import Clang
from cpp_contracts.inventory import native_roles


QUERIES = ("set bind-root false", "set traversal AsIs", "set output diag",
           'match cxxConstructExpr(hasDeclaration(cxxConstructorDecl().bind("callee"))).bind("expression")')


class NativeQueryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.header = self.root / "choice.hh"
        self.header.write_text("struct Choice { Choice(int) {} Choice(double) {} };\n")
        self.path = self.root / "choice.cc"
        self.path.write_text('#include "choice.hh"\nChoice select(int n) { return Choice(n); }\n')
        self.source = SourceContext(self.root, (".",))
        self.clang = Clang()

    def capture(self, tu, **options):
        return capture_query(self.clang, tu, self.source, queries=QUERIES,
                             transport_id="selected-constructor-fixture-v1", timeout=20, **options)

    def test_native_selected_constructor_and_role_wrapper_replay(self):
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            roles = native_roles.capture(self.clang, tu, self.source)
            original_roles = copy.deepcopy(tu.native_role_receipt)
            result = self.capture(tu)
            self.assertEqual(result["receipt"]["raw_output_sha256"], hashlib.sha256(result["raw_output"]).hexdigest())
            self.assertEqual(result["receipt"]["transport"]["caller"]["module"], __name__)
            records = native_roles._sections(result["raw_output"].decode(), expected_sections=1)
            self.assertEqual(len(records[0]), 1)
            endpoint = native_roles._diagnostic(records[0][0], ("callee", "expression"))["callee"][0]
            candidates = [cursor for cursor, _ in function_cursors(self.clang, tu, self.source)
                          if self.clang.kind(cursor) == "CXXConstructor"
                          and (lambda point: (point["file"], point["line"], point["column"]) == endpoint)(
                              self.clang.location(self.clang.getCursorLocation(cursor)))]
            self.assertEqual(len(candidates), 1)
            self.assertIn("(int)", self.clang.string(self.clang.getTypeSpelling(self.clang.getCursorType(candidates[0]))))
            self.assertTrue(canonical_identity(self.clang, candidates[0], self.source)[0].startswith("clang:"))
            replay = self.capture(tu, expected=result)
            self.assertEqual(replay["receipt"], result["receipt"])
            self.assertEqual(tu.native_role_receipt, original_roles)
            self.assertEqual(native_roles.capture(self.clang, tu, self.source).normalized(), roles.normalized())
            self.assertEqual(tu.native_role_receipt, original_roles)

    def test_rejects_stale_context_driver_transport_and_raw_metadata(self):
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            original = self.capture(tu)
            for field in ("source_root", "working_directory", "arguments", "toolchain", "transport", "dependencies"):
                changed = copy.deepcopy(original)
                changed["receipt"][field] = {"wrong": "context"}
                changed["receipt"]["fingerprint"] = native_roles._digest(
                    {key: value for key, value in changed["receipt"].items() if key != "fingerprint"})
                with self.subTest(field=field), self.assertRaisesRegex(native_roles.NativeRoleError, "replay inputs differ"):
                    self.capture(tu, expected=changed)
            changed = copy.deepcopy(original)
            changed["raw_output"] += b"unknown output"
            with self.assertRaisesRegex(native_roles.NativeRoleError, "raw bytes or receipt fingerprint"):
                self.capture(tu, expected=changed)
            changed = copy.deepcopy(original)
            changed["unknown"] = True
            with self.assertRaisesRegex(native_roles.NativeRoleError, "unknown schema"):
                self.capture(tu, expected=changed)
            changed = copy.deepcopy(original)
            changed["receipt"]["vfs"]["fallthrough"] = 0
            changed["receipt"]["fingerprint"] = native_roles._digest(
                {key: value for key, value in changed["receipt"].items() if key != "fingerprint"})
            with self.assertRaisesRegex(native_roles.NativeRoleError, "replay inputs differ"):
                self.capture(tu, expected=changed)
        self.header.write_text("struct Choice { Choice(int) { int changed = 1; } Choice(double) {} };\n")
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            with self.assertRaisesRegex(native_roles.NativeRoleError, "replay inputs differ"):
                self.capture(tu, expected=original)

    def test_rejects_query_commands_unknown_output_and_changed_native_driver(self):
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            for commands in (("quit",), ("file /tmp/query",), ("set output diag\nquit",),
                             ('match functionDecl();quit',), ('match functionDecl(hasName("unterminated))',),
                             [*QUERIES]):
                with self.subTest(commands=commands), self.assertRaises(native_roles.NativeRoleError):
                    capture_query(self.clang, tu, self.source, queries=commands, transport_id="fixture-v1")
            for transport_id in ("", "unversioned", {"id": "fixture-v1"}):
                with self.subTest(transport_id=transport_id), self.assertRaises(native_roles.NativeRoleError):
                    capture_query(self.clang, tu, self.source, queries=QUERIES, transport_id=transport_id)
            with self.assertRaises(native_roles.NativeReplayError):
                capture_query(self.clang, tu, self.source, transport_id="invalid-matcher-v1",
                              queries=("set output diag", "match functionDecl(nonexistentMatcher())"), timeout=20)
            run = native_roles.replay._run
            def unknown(command, **options):
                output, diagnostic = run(command, **options)
                if "-c" in command and command[0].endswith("clang-query"):
                    output += b"unknown native transport output\n"
                return output, diagnostic
            with patch.object(native_roles.replay, "_run", unknown):
                with self.assertRaisesRegex(native_roles.NativeRoleError, "unexpected output"):
                    self.capture(tu)
            identity = native_roles.driver_identity
            count = 0
            def changed_driver(*arguments):
                nonlocal count
                count += 1
                receipt = identity(*arguments)
                return {**receipt, "sha256": "0" * 64} if count > 1 else receipt
            with patch.object(native_roles, "driver_identity", changed_driver):
                with self.assertRaisesRegex(native_roles.NativeRoleError, "changed during capture"):
                    self.capture(tu)
            helper = self.root / "query_producer.py"
            helper.write_text("from cpp_contracts.inventory import capture_query\nQUERIES = " + repr(QUERIES) +
                              "\ndef capture(clang, tu, source):\n"
                              "    return capture_query(clang, tu, source, queries=QUERIES, "
                              "transport_id='caller-implementation-fixture-v1', timeout=20)\n")
            spec = importlib.util.spec_from_file_location("native_query_fixture_producer", helper)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            def changed_caller(command, **options):
                result = run(command, **options)
                if "-c" in command and command[0].endswith("clang-query"):
                    helper.write_text(helper.read_text() + "\n# actual caller byte mutation\n")
                return result
            with patch.object(native_roles.replay, "_run", changed_caller):
                with self.assertRaisesRegex(native_roles.NativeRoleError, "changed during capture"):
                    module.capture(self.clang, tu, self.source)


if __name__ == "__main__":
    unittest.main()
