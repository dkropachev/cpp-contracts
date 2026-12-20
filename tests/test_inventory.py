"""Integration checks against the pinned real Clang AST, not mock cursors."""

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import InventoryError, inventory
from cpp_contracts.inventory.clang import Clang


FIXTURES = Path(__file__).parent / "fixtures" / "inventory"
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        shutil.copytree(FIXTURES, self.root, dirs_exist_ok=True)
        self.database = self.root / "compile_commands.json"
        self.commands = [{"directory": str(self.root), "file": f"src/{name}.cc",
                          "arguments": ["clang++", "-std=c++20", "-Iinclude", "-c", f"src/{name}.cc", "-o", f"{name}.o"]}
                         for name in ("first", "second")]
        self.write_commands()

    def write_commands(self):
        self.database.write_text(json.dumps(self.commands))

    def run_inventory(self, **options):
        return inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                         ENVIRONMENT / "toolchain.lock.json", **options)

    def selected(self, **options):
        return self.run_inventory(selected_profiles=["c++23-dev"], **options)["profiles"][0]

    def by_name(self, profile):
        return {entry["qualified_name"]: entry for entry in profile["functions"]}

    def test_all_profiles_and_core_constructs(self):
        report = self.run_inventory()
        self.assertEqual(len(report["profiles"]), 6)
        for profile in report["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            entries = profile["functions"]
            names = [entry["qualified_name"] for entry in entries]
            self.assertEqual(names.count("sample::overloaded"), 2)
            self.assertEqual(names.count("sample::identity"), 3)
            self.assertEqual(names.count("sample::constrained"), 2)
            self.assertEqual(names.count("sample::Box::get"), 2)
            overloads = [entry for entry in entries if entry["qualified_name"] == "sample::overloaded"]
            for entry in overloads:
                self.assertEqual(entry["ownership"], "definition")
                self.assertEqual(entry["owner"]["file"], "src/first.cc")
                self.assertEqual(len(entry["declarations"]), 2)
                self.assertEqual(len(entry["translation_units"]), 2)
            int_overload = next(entry for entry in overloads if entry["signature"] == "int (int)")
            self.assertEqual(int_overload["parameters"][0]["name"], "definition_name")
            lambdas = [entry for entry in entries if entry["kind"] == "LambdaCallOperator"]
            self.assertEqual(len(lambdas), 4)
            self.assertEqual(len({entry["id"] for entry in lambdas}), 4)
            self.assertTrue(any(entry["template_parameters"] for entry in lambdas))
            self.assertTrue(any(not entry["parameters"] for entry in lambdas))
            self.assertTrue(any(entry["classification"] == "deleted" for entry in entries))
            self.assertEqual(sum(entry["classification"] == "defaulted" for entry in entries), 2)
            self.assertFalse(any("ImplicitOnly::" in name for name in names))
            other = next(entry for entry in entries if entry["qualified_name"] == "sample::other")
            template_refs = [ref for ref in other["references"] if "identity" in ref["usr"] or "@F@get" in ref["usr"]]
            self.assertTrue(template_refs)
            self.assertTrue(all(ref["id"] in {entry["id"] for entry in entries} for ref in template_refs))
            api = next(entry for entry in entries if entry["qualified_name"] == "sample::declaration_only")
            self.assertEqual(api["ownership"], "declaration")
            self.assertEqual(api["classification"], "declaration-only")
            self.assertFalse(any(name in names for name in ("vendored_function", "generated_function", "test_function", "app_function")))
            macro = next(entry for entry in entries if entry["qualified_name"] == "sample::from_macro")
            self.assertEqual(macro["macro_provenance"][0]["name"], "MAKE_FUNCTION")
            self.assertEqual(macro["macro_provenance"][0]["definition"]["file"], "include/detail.hh")
            private = next(entry for entry in entries if entry["qualified_name"] == "sample::Hidden::secret")
            self.assertIn("Private", private["result_type"])
            unnamed = next(entry for entry in entries if entry["qualified_name"].endswith("::method"))
            self.assertTrue(any("anonymous_anchor" in item for item in unnamed["contexts"]))
            operator = next(entry for entry in entries if entry["qualified_name"] == "sample::Hidden::operator()")
            self.assertEqual(operator["qualifiers"]["ref"], "&")
            self.assertTrue(operator["qualifiers"]["const"])
            self.assertIn("noexcept", operator["signature"])
            method_template = next(entry for entry in entries if entry["qualified_name"] == "sample::Hidden::method_template")
            self.assertEqual(method_template["qualifiers"]["ref"], "&&")
            self.assertTrue(method_template["qualifiers"]["const"])
            if profile["id"].endswith("release"):
                self.assertIn("sample::release_only", names)
            else:
                self.assertNotIn("sample::release_only", names)

    def test_stable_overload_identity_across_source_edit_and_root_move(self):
        before = self.selected()
        self.assertEqual(before["status"], "inventoried", before)
        file = self.root / "src/first.cc"
        file.write_text(file.read_text().replace("definition_name + dependency_value", "definition_name + dependency_value + 1"))
        after = self.selected()
        old = next(entry for entry in before["functions"] if entry["qualified_name"] == "sample::overloaded" and entry["signature"] == "int (int)")
        new = next(entry for entry in after["functions"] if entry["id"] == old["id"])
        self.assertNotEqual(old["source_fingerprint"], new["source_fingerprint"])
        self.assertNotEqual(old["dependency_fingerprint"], new["dependency_fingerprint"])
        with tempfile.TemporaryDirectory() as destination:
            moved = Path(destination)
            shutil.copytree(self.root, moved, dirs_exist_ok=True)
            commands = copy.deepcopy(self.commands)
            for command in commands:
                command["directory"] = destination
            database = moved / "compile_commands.json"
            database.write_text(json.dumps(commands))
            relocated = inventory(moved, database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                                  selected_profiles=["c++23-dev"])["profiles"][0]
            self.assertEqual({entry["id"] for entry in after["functions"]}, {entry["id"] for entry in relocated["functions"]})

    def test_macro_dependency_edit_invalidates_without_source_change(self):
        before = self.selected()
        header = self.root / "include/detail.hh"
        header.write_text(header.read_text().replace("value + 7", "value + 8"))
        after = self.selected()
        old = self.by_name(before)["sample::from_macro"]
        new = self.by_name(after)["sample::from_macro"]
        self.assertEqual(old["id"], new["id"])
        self.assertEqual(old["source_fingerprint"], new["source_fingerprint"])
        self.assertNotEqual(old["dependency_fingerprint"], new["dependency_fingerprint"])

    def test_parse_error_never_publishes_partial_inventory(self):
        (self.root / "src/second.cc").write_text("int broken( {\n")
        profile = self.selected()
        self.assertEqual(profile["status"], "unsupported")
        self.assertEqual(profile["functions"], [])
        self.assertTrue(any(item["severity"] >= 3 for item in profile["translation_units"][-1]["diagnostics"]))

    def test_unexamined_and_unknown_profiles(self):
        report = self.run_inventory(selected_profiles=["c++23-dev"])
        self.assertEqual(sum(item["status"] == "unexamined" for item in report["profiles"]), 5)
        with self.assertRaises(InventoryError):
            self.run_inventory(selected_profiles=["invented"])

    def test_command_changes_and_internal_calls_are_visible(self):
        before = self.selected()
        self.commands[0]["arguments"].append("-DCHANGED_INPUT=1")
        self.write_commands()
        after = self.selected()
        old = self.by_name(before)["sample::invoke"]
        new = self.by_name(after)["sample::invoke"]
        self.assertNotEqual(old["dependency_fingerprint"], new["dependency_fingerprint"])
        self.assertTrue(any(ref["usr"].endswith("@F@overloaded#I#") and not ref["external"] for ref in new["references"]))

    def test_internal_linkage_same_basename_stays_distinct(self):
        self.commands = []
        for directory in ("src/a", "src/b"):
            (self.root / directory).mkdir()
            (self.root / directory / "local.cc").write_text("static int local() { return 1; }\n")
            self.commands.append({"directory": str(self.root), "file": directory + "/local.cc",
                                  "arguments": ["clang++", "-c", directory + "/local.cc"]})
        self.write_commands()
        profile = self.selected()
        self.assertEqual(profile["status"], "inventoried", profile)
        self.assertEqual(len(profile["functions"]), 2)
        self.assertEqual(len({entry["id"] for entry in profile["functions"]}), 2)

    def test_fingerprints_use_parsed_buffers_when_disk_changes_after_parse(self):
        before = self.selected()
        parse = Clang.parse
        source = self.root / "src/first.cc"

        def parse_then_edit(clang, path, arguments):
            unit = parse(clang, path, arguments)
            if Path(path) == source:
                source.write_text(source.read_text().replace("definition_name + dependency_value", "definition_name + dependency_value + 1"))
            return unit

        with patch.object(Clang, "parse", parse_then_edit):
            during = self.selected()
        after = self.selected()
        self.assertEqual(during["status"], "inventoried", during)
        old = self.by_name(before)["sample::invoke"]
        captured = self.by_name(during)["sample::invoke"]
        changed = self.by_name(after)["sample::invoke"]
        self.assertEqual(old["source_fingerprint"], captured["source_fingerprint"])
        self.assertNotEqual(captured["source_fingerprint"], changed["source_fingerprint"])

    def test_unavailable_dialect_configuration_is_explicit(self):
        source = self.root / "src/first.cc"
        source.write_text(source.read_text() + "\n#if __cplusplus > 202302L\n#error unsupported fixture dialect\n#endif\n")
        report = self.run_inventory()
        for profile in report["profiles"]:
            expected = "unsupported" if profile["id"].startswith("c++26") else "inventoried"
            self.assertEqual(profile["status"], expected, profile)
            if expected == "unsupported":
                self.assertEqual(profile["functions"], [])

    def test_cli_failure_removes_stale_success_output(self):
        output = self.root / "build/inventory.json"
        command = [sys.executable, "-m", "cpp_contracts.inventory", "--source-root", str(self.root),
                   "--compilation-database", str(self.database), "--profiles", str(ENVIRONMENT / "profiles.json"),
                   "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"), "--profile", "c++23-dev",
                   "--output", str(output)]
        success = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(success.returncode, 0, success.stderr)
        self.assertEqual(json.loads(output.read_text())["profiles"][0]["status"], "inventoried")
        self.database.write_text("bad json")
        failure = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(failure.returncode, 2)
        self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
