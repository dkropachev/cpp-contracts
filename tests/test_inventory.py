"""Integration checks against the pinned real Clang AST, not mock cursors."""

from collections import deque
import copy
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import (InventoryError, SourceContext, canonical_identity,
                                     compilation_arguments, driver_identity, function_cursors, inventory, source_function_type)
from cpp_contracts.inventory.clang import Clang


FIXTURES = Path(__file__).parent / "fixtures" / "inventory"
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


@contextmanager
def parsed_with_mutation(parse, clang, path, arguments, mutation):
    with parse(clang, path, arguments) as unit:
        mutation()
        yield unit


class ConfiguredCommandTests(unittest.TestCase):
    def test_exact_cmake_build_modes(self):
        driver = "/tool/bin/clang++"
        debug = ["-g", "-fsanitize=address", "-fsanitize=undefined", "-fsanitize=vptr"]
        release = ["-O2", "-g", "-DNDEBUG"]
        for dialect in ("gnu++23", "gnu++26"):
            common = ["--target=x86_64-unknown-linux-gnu", "-march=x86-64-v3"]
            def replay(mode, flags):
                args = [driver, *common, *flags, "-o", "unit.o", "-c", "unit.cc"]
                return compilation_arguments(dict(directory="/source", file="unit.cc", arguments=args),
                                             Path("/source"), dialect, mode, "x86_64-unknown-linux-gnu",
                                             "x86-64-v3", "/resource", configured_driver=driver)[1][:-4]

            for mode in (debug, release):
                flags = [mode[0], "-std=" + dialect, "-gz", *mode[1:]]
                self.assertEqual(replay(mode, flags), [*common, *flags])
                for extra in ("-O0", "-g", "-DNDEBUG", "-DNDEBUG=1", "-UNDEBUG",
                              "-D NDEBUG=1", "-DNDEBUG(x)=1", "-fsanitize=address",
                              "-fno-sanitize=all", "-fsanitize=thread"):
                    with self.subTest(mode=mode, extra=extra), self.assertRaises(InventoryError):
                        replay(mode, [*flags, extra])
                for changed in (flags[:-1], flags[::-1], flags[1:]):
                    with self.subTest(mode=mode, flags=changed), self.assertRaises(InventoryError):
                        replay(mode, changed)
            for mode in (["-O2"], ["-O2", "-fsanitize=address"]):
                with self.assertRaises(InventoryError):
                    replay(mode, ["-O2", "-std=" + dialect, "-fsanitize=address"])

    def test_configured_command_rejects_mismatches(self):
        driver = '/tool/bin/clang++'
        flags = ['--target=x86_64-unknown-linux-gnu', '-march=x86-64-v3', '-std=gnu++23', '-O2']
        def parse(args):
            command = dict(directory='/source', file='unit.cc', arguments=args)
            return compilation_arguments(command, Path('/source'), 'gnu++23', ['-O2'],
                                         'x86_64-unknown-linux-gnu', 'x86-64-v3', '/resource',
                                         configured_driver=driver)
        original = [driver, *flags, '-c', 'unit.cc']
        self.assertEqual(parse(original)[1][:-4], flags)
        for extra in ['-std=c++23', '-march=native', '--target=other', '-O0', '-x', '@args',
                      '-include-pch', '-working-directory=elsewhere', '-o', 'other.cc']:
            with self.subTest(extra=extra), self.assertRaises(InventoryError):
                parse([driver, *flags, extra, '-c', 'unit.cc'])
        for args in [original[:-1] + ['other.cc'], ['/other/clang++', *original[1:]],
                     [driver, *flags[:-1], '-c', 'unit.cc']]:
            with self.subTest(args=args), self.assertRaises(InventoryError):
                parse(args)


class InventoryFixture(unittest.TestCase):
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


class InventoryTests(InventoryFixture):
    def selected(self, **options):
        return self.run_inventory(selected_profiles=["c++23-dev"], **options)["profiles"][0]

    def by_name(self, profile):
        return {entry["qualified_name"]: entry for entry in profile["functions"]}

    def copy_driver(self):
        original = driver_identity()
        resource = Path(subprocess.run([original["path"], "-print-resource-dir"],
                                       capture_output=True, text=True, check=True).stdout.strip()).resolve()
        directory = self.root / "driver"
        (directory / "bin").mkdir(parents=True)
        # Preserve the native driver's runtime/resource layout in this temporary
        # prefix without changing the pinned installed executable or libraries.
        (directory / "lib64").symlink_to(resource.parents[1], target_is_directory=True)
        executable = directory / "bin/clang-test"
        shutil.copy2(original["path"], executable)
        return executable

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
            self.assertEqual(names.count("sample::member_constraint"), 2)
            self.assertEqual(names.count("sample::concept_pick"), 2)
            self.assertEqual(names.count("sample::sized_pick"), 2)
            self.assertEqual(names.count("sample::abbreviated_pick"), 2)
            self.assertEqual(names.count("sample::macro_pick"), 2)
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
            self.assertEqual(len(lambdas), 9)
            self.assertEqual(len({entry["id"] for entry in lambdas}), 9)
            self.assertTrue(any(entry["template_parameters"] for entry in lambdas))
            self.assertTrue(any(not entry["parameters"] for entry in lambdas))
            self.assertTrue(any(entry["classification"] == "deleted" for entry in entries))
            for name in ("sample::prohibited", "sample::macro_prohibited"):
                self.assertEqual(next(entry for entry in entries if entry["qualified_name"] == name)["classification"], "deleted")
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
            conversion = next(entry for entry in entries if entry["qualified_name"] == "sample::Hidden::operator bool")
            self.assertEqual(conversion["kind"], "CXXConversion")
            self.assertEqual(conversion["result_type"], "bool")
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

    def test_macro_provenance_uses_expansion_file_at_matching_offsets(self):
        (self.root / "include/z.hh").write_text("DECLARE(shared)\nDECLARE(first)\n")
        (self.root / "include/a.hh").write_text("DECLARE(shared)\nDECLARE(other)\n")
        (self.root / "include/plain.hh").write_text("int plain();\n")
        (self.root / "src/first.cc").write_text('''\
#define DECLARE(name) int name();
#include "z.hh"
#include "a.hh"
#include "plain.hh"
''')
        (self.root / "src/second.cc").write_text("")
        profile = self.selected()
        self.assertEqual(profile["status"], "inventoried", profile)
        names = self.by_name(profile)
        for name, files in (("shared", ["include/z.hh", "include/a.hh"]),
                            ("first", ["include/z.hh"]), ("other", ["include/a.hh"]), ("plain", [])):
            provenance = names[name]["macro_provenance"]
            self.assertEqual([macro["expansion"]["file"] for macro in provenance], files, name)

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

    def test_actual_driver_selection_and_same_version_mutation_invalidate_receipts(self):
        executable = self.copy_driver()
        environment = {"CLANGXX": executable.name,
                       "PATH": str(executable.parent) + os.pathsep + os.environ.get("PATH", "")}
        with patch.dict(os.environ, environment):
            selected = driver_identity()
            self.assertEqual(selected["path"], str(executable.resolve()))
            run = subprocess.run
            with patch("cpp_contracts.inventory.extract.subprocess.run", wraps=run) as calls:
                before = self.run_inventory(selected_profiles=["c++23-dev"])
                with executable.open("ab") as stream:
                    stream.write(b"\0inventory-driver-mutation\0")
                after = self.run_inventory(selected_profiles=["c++23-dev"])
                resource_queries = [call for call in calls.call_args_list if call.args[0][-1] == "-print-resource-dir"]
                self.assertEqual(len(resource_queries), 2)
        self.assertEqual(before["toolchain"]["driver_executable"], selected)
        self.assertNotEqual(selected["sha256"], after["toolchain"]["driver_executable"]["sha256"])
        self.assertEqual(before["toolchain"]["driver"], after["toolchain"]["driver"])
        old, new = before["profiles"][0], after["profiles"][0]
        self.assertEqual(old["status"], "inventoried", old)
        self.assertEqual(new["status"], "inventoried", new)
        self.assertNotEqual(old["input_fingerprint"], new["input_fingerprint"])
        self.assertEqual({entry["id"] for entry in old["functions"]}, {entry["id"] for entry in new["functions"]})
        old_dependencies = {entry["id"]: entry["dependency_fingerprint"] for entry in old["functions"]}
        self.assertEqual(old_dependencies, {entry["id"]: entry["dependency_fingerprint"] for entry in new["functions"]})
        receipt = after["toolchain"]["libclang_library"]
        self.assertIn("path", receipt)
        with Path(receipt["path"]).open("rb") as stream:
            self.assertEqual(receipt["sha256"], hashlib.file_digest(stream, "sha256").hexdigest())

    def test_driver_mutation_during_extraction_prevents_report_publication(self):
        executable = self.copy_driver()
        parse = Clang.parse
        changed = False

        def parse_then_mutate(clang, path, arguments):
            def mutate():
                nonlocal changed
                if not changed:
                    with executable.open("ab") as stream:
                        stream.write(b"\0changed-during-extraction\0")
                    changed = True
            return parsed_with_mutation(parse, clang, path, arguments, mutate)

        with patch.dict(os.environ, {"CLANGXX": str(executable)}):
            with patch.object(Clang, "parse", parse_then_mutate):
                with self.assertRaisesRegex(InventoryError, "changed during inventory"):
                    self.selected()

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
            def edit():
                if Path(path) == source:
                    source.write_text(source.read_text().replace("definition_name + dependency_value", "definition_name + dependency_value + 1"))
            return parsed_with_mutation(parse, clang, path, arguments, edit)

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

    def test_constraint_bindings_preserve_member_roles_and_constructor_stability(self):
        before = self.selected()
        self.assertEqual(before["status"], "inventoried", before)
        header = self.root / "include/api.hh"
        header.write_text(header.read_text().replace("n(1)", "n(2)")
                          .replace("T left) requires requires { left.left; }", "T renamed) requires requires { renamed.left; }"))
        after = self.selected()
        old = next(entry for entry in before["functions"] if entry["kind"] == "CXXConstructor" and "Stable" in entry["qualified_name"])
        new = next(entry for entry in after["functions"] if entry["id"] == old["id"])
        self.assertNotEqual(old["source_fingerprint"], new["source_fingerprint"])
        self.assertEqual({entry["id"] for entry in before["functions"] if entry["qualified_name"] == "sample::member_constraint"},
                         {entry["id"] for entry in after["functions"] if entry["qualified_name"] == "sample::member_constraint"})

    def test_constructor_templates_separate_constraints_from_initializers(self):
        header = self.root / "include/constructor.hh"
        header.write_text('''
#include <functional>
struct Base {};
struct Constructor : Base {
    int n;
    template<class T> requires (sizeof(T) > 0 ? true : false)
    Constructor(T);
    template<class T> requires (sizeof(T) > 1 ? true : false)
    Constructor(T);
};
template<class U> requires (sizeof(U) > 0 ? true : false)
Constructor::Constructor(U) : Base(), n(1) {}
template<class V> requires (sizeof(V) > 1 ? true : false)
Constructor::Constructor(V) : Base(), n(1) {}
inline std::function<void()> callback([] {});
''')
        for name in ("first", "second"):
            (self.root / f"src/{name}.cc").write_text('#include "constructor.hh"\n')
        before = self.run_inventory()
        for profile in before["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            constructors = [entry for entry in profile["functions"]
                            if entry["qualified_name"] == "Constructor::Constructor"]
            self.assertEqual(len(constructors), 2)
            self.assertEqual(len({entry["id"] for entry in constructors}), 2)
            self.assertTrue(all(len(entry["translation_units"]) == 2 for entry in constructors))
            self.assertTrue(all(len(entry["declarations"]) == 2 for entry in constructors))
        header.write_text(header.read_text().replace("Base(), n(1)", "Base{}, n(2)"))
        after = self.run_inventory()
        for old, new in zip(before["profiles"], after["profiles"]):
            self.assertEqual(new["status"], "inventoried", new)
            old_entries = {entry["id"]: entry for entry in old["functions"]
                           if entry["qualified_name"] == "Constructor::Constructor"}
            new_entries = {entry["id"]: entry for entry in new["functions"]
                           if entry["qualified_name"] == "Constructor::Constructor"}
            self.assertEqual(old_entries.keys(), new_entries.keys())
            self.assertTrue(all(old_entries[key]["source_fingerprint"] != new_entries[key]["source_fingerprint"]
                                for key in old_entries))
        header.write_text(header.read_text().replace("sizeof(T) > 1", "sizeof(T) > 2")
                          .replace("sizeof(V) > 1", "sizeof(V) > 2"))
        changed = self.selected()
        self.assertEqual(changed["status"], "inventoried", changed)
        old_ids = {entry["id"] for entry in before["profiles"][0]["functions"]
                   if entry["qualified_name"] == "Constructor::Constructor"}
        new_ids = {entry["id"] for entry in changed["functions"]
                   if entry["qualified_name"] == "Constructor::Constructor"}
        self.assertEqual(len(old_ids & new_ids), 1)

    def test_cursor_kind_spelling_is_reused_only_within_one_clang_binding(self):
        file = self.root / "src/first.cc"
        file.write_text("int first(); int second(); int value;\n")
        for clang in (Clang(), Clang()):
            with patch.object(clang, "getCursorKindSpelling", wraps=clang.getCursorKindSpelling) as spell:
                for _ in range(2):
                    with clang.parse(file, ["-std=c++23"]) as tu:
                        kinds = [clang.kind(node) for node in clang.children(clang.getTranslationUnitCursor(tu.handle))
                                 if clang.string(clang.getCursorSpelling(node)) in {"first", "second", "value"}]
                        self.assertEqual(kinds, ["FunctionDecl", "FunctionDecl", "VarDecl"])
                self.assertEqual(spell.call_count, 2)

    def test_constructor_failures_dispose_native_resources(self):
        clang = Clang()
        with patch.object(clang, "createIndex", wraps=clang.createIndex) as create:
            with self.assertRaises(TypeError):
                clang.parse(self.root / "src/first.cc", [None])
            create.assert_not_called()
        with patch.object(clang, "parseTranslationUnit2", side_effect=RuntimeError("native call failed")):
            with patch.object(clang, "disposeIndex", wraps=clang.disposeIndex) as dispose:
                with self.assertRaisesRegex(RuntimeError, "native call failed"):
                    clang.parse(self.root / "src/first.cc", [])
                dispose.assert_called_once()

    def assert_source_cursor_bindings(self):
        profile = self.selected()
        clang, found = Clang(), set()
        entries = {entry["id"]: entry for entry in profile["functions"]}
        for command in self.commands:
            filename, arguments, directory = compilation_arguments(command, self.root, "c++23", ["-O2", "-UNDEBUG"],
                                                                   "x86_64-unknown-linux-gnu", "x86-64-v3")
            source = SourceContext(self.root, ["."], directory)
            with clang.parse(filename, arguments) as tu:
                for cursor, is_lambda in function_cursors(clang, tu, source):
                    identifier = canonical_identity(clang, cursor, source)[0]
                    found.add(identifier)
                    self.assertEqual(source_function_type(clang, cursor, source)["canonical_signature"],
                                     entries[identifier]["canonical_signature"])
        self.assertEqual(found, {entry["id"] for entry in profile["functions"]})

    def test_source_cursor_bindings_cover_every_inventory_identity(self):
        self.assert_source_cursor_bindings()

    def test_extract_resolves_each_filename_once_per_declaration(self):
        from cpp_contracts.inventory.extract import _extract

        header = self.root / "src/begin.hh"
        header.write_text("void\n")
        file = self.root / "src/first.cc"
        file.write_text('void one();\n#include "begin.hh"\ntwo();\n')
        clang, source = Clang(), SourceContext(self.root, ["."])
        with clang.parse(file, ["-std=c++23"]) as tu:
            with patch.object(source, "path", wraps=source.path) as resolve:
                entries, excluded = _extract(clang, tu, source, "src/first.cc")
        self.assertEqual(excluded, {})
        self.assertEqual([Path(call.args[0]) for call in resolve.call_args_list], [file, file, header])
        declarations = {entry["qualified_name"]: entry["declarations"][0] for entry in entries.values()}
        self.assertIsNot(declarations["one"]["location"], declarations["one"]["spelling_location"])
        self.assertEqual(declarations["two"]["extent"], {
            "begin": {"file": "src/begin.hh", "line": 1, "column": 1, "offset": 0},
            "end": {"file": "src/first.cc", "line": 3, "column": 6, "offset": file.read_text().index("two") + 5},
        })

    def test_declaration_paths_refresh_between_macro_expansions(self):
        from cpp_contracts.inventory.extract import _function

        file = self.root / "src/first.cc"
        file.write_text("#define DECLARE(name) void name()\nDECLARE(one);\nDECLARE(two);\n")
        other = self.root / "src/second.cc"
        other.write_text(file.read_text())
        alias = self.root / "src/alias.cc"
        alias.symlink_to(file)
        clang, source = Clang(), SourceContext(self.root, ["."])
        with clang.parse(alias, ["-std=c++23"]) as tu:
            (first, _), (second, _) = function_cursors(clang, tu, source)
            before = _function(clang, first, source, {})["declarations"][0]
            alias.unlink()
            alias.symlink_to(other)
            after = _function(clang, second, source, {})["declarations"][0]
        for declaration, filename in ((before, "src/first.cc"), (after, "src/second.cc")):
            self.assertEqual(declaration["location"]["file"], filename)
            self.assertEqual(declaration["spelling_location"]["file"], filename)
            self.assertEqual(declaration["location"]["column"], 1)
            self.assertEqual(declaration["spelling_location"]["column"], 9)

    def test_source_walk_resolves_only_function_and_lambda_scope(self):
        from cpp_contracts.inventory.extract import _source_nodes

        header = self.root / "include/other.hh"
        header.write_text("int ignored() { return 1; }\nauto hidden = [] { return 2; };\n")
        file = self.root / "src/first.cc"
        file.write_text('#include "other.hh"\nint twice(int x) { return x + x; }\n')
        clang, source = Clang(), SourceContext(self.root, ["src"])
        with clang.parse(file, ["-I" + str(header.parent), "-std=c++23"]) as tu:
            with patch.object(source, "absolute", wraps=source.absolute) as resolve:
                nodes = list(_source_nodes(clang, tu, source))
            self.assertEqual([Path(call.args[0]) for call in resolve.call_args_list], [header, header, file])
            # The excluded function stops descent, but the excluded lambda still yields its body.
            self.assertEqual([(clang.kind(node), clang.string(clang.getCursorSpelling(owner)) if owner else None)
                              for node, owner, _ in nodes if clang.kind(node) in {"IntegerLiteral", "DeclRefExpr"}],
                             [("IntegerLiteral", None), ("DeclRefExpr", "twice"), ("DeclRefExpr", "twice")])

    def test_source_walk_discards_replay_for_a_distinct_cursor_object(self):
        file = self.root / "src/first.cc"
        file.write_text("void f() { auto local = [] {}; }\n")
        clang, source = Clang(), SourceContext(self.root, ["."])
        with clang.parse(file, ["-std=c++23"]) as tu:
            replay = deque()
            functions = function_cursors(clang, tu, source, child_replay=replay)
            outer, _ = next(functions)
            # Identical native cursor data alone must never authorize reuse.
            replay.append((type(outer).from_buffer_copy(outer), []))
            self.assertEqual([is_lambda for _, is_lambda in functions], [True])
            self.assertFalse(replay)

    def test_extract_skips_unused_body_locations_and_keeps_call_site(self):
        from cpp_contracts.inventory.extract import _extract

        (self.root / "include/other.hh").write_text("int other(int);\n")
        file = self.root / "src/first.cc"
        code = '''#include "other.hh"
int f(int x) {
    x += 1;
    return other(x);
}
'''
        file.write_text(code)
        clang, source = Clang(), SourceContext(self.root, ["src"])
        location, decoded = clang.location, []

        def record_location(*args, **kwargs):
            result = location(*args, **kwargs)
            decoded.append((result["file"], result["line"]))
            return result

        with clang.parse(file, ["-I" + str(self.root / "include"), "-std=c++23"]) as tu:
            with patch.object(clang, "location", record_location):
                entries, excluded = _extract(clang, tu, source, "src/first.cc")
        self.assertNotIn((str(file), 3), decoded)  # x += 1 has no function references.
        self.assertEqual(excluded, {"outside-library-prefixes": 1})
        entry, = entries.values()
        reference, = entry["references"]
        self.assertTrue(reference["external"])
        self.assertEqual(reference["location"]["file"], "src/first.cc")
        self.assertEqual(reference["location"]["offset"], code.index("other(x)"))

    def test_extract_keeps_first_reference_per_merged_owner_and_location(self):
        from cpp_contracts.inventory.extract import _extract

        header = self.root / "src/calls.hh"
        code = """int a();
void b();
#define CALLS b(); a(); b(); auto nested = [] { b(); };
void f(int x = a());
inline void f(int x) { a(); CALLS a(); }
"""
        header.write_text(code)
        clang = Clang()
        for name in ("src/first.cc", "src/second.cc"):
            file = self.root / name
            file.write_text('#include "calls.hh"\n')
            with clang.parse(file, ["-std=c++23"]) as tu:
                entries, excluded = _extract(clang, tu, SourceContext(self.root, ["."]), name)
            self.assertEqual(excluded, {})
            functions = {entry["qualified_name"]: entry for entry in entries.values()}
            outer = functions["f"]
            self.assertEqual(len(outer["declarations"]), 2)
            macro = code.rindex("CALLS")
            # Clang visits the inherited default argument again on the definition.
            self.assertEqual([(ref["id"], ref["location"]["offset"]) for ref in outer["references"]], [
                (functions["a"]["id"], code.index("a())")),
                (functions["a"]["id"], code.index("a(); CALLS")),
                (functions["b"]["id"], macro),
                (functions["a"]["id"], macro),
                (functions["a"]["id"], code.rindex("a();")),
            ])
            nested, = [entry for entry in entries.values() if entry["kind"] == "LambdaCallOperator"]
            self.assertEqual(nested["references"], [outer["references"][2]])

    def test_extract_keeps_equal_call_offsets_in_different_files(self):
        from cpp_contracts.inventory.extract import _extract

        for name in ("one.hh", "two.hh"):
            (self.root / "src" / name).write_text("target();\n")
        file = self.root / "src/first.cc"
        file.write_text('void target();\nvoid f() {\n#include "one.hh"\n#include "two.hh"\n}\n')
        clang = Clang()
        with clang.parse(file, ["-std=c++23"]) as tu:
            entries, _ = _extract(clang, tu, SourceContext(self.root, ["."]), "src/first.cc")
        owner, = [entry for entry in entries.values() if entry["qualified_name"] == "f"]
        self.assertEqual([ref["location"] for ref in owner["references"]], [
            {"file": "src/one.hh", "line": 1, "column": 1, "offset": 0},
            {"file": "src/two.hh", "line": 1, "column": 1, "offset": 0},
        ])

    def test_source_walk_propagates_later_scope_resolution_failure(self):
        file = self.root / "src/first.cc"
        file.write_text("void f() { auto local = [] {}; }\n")
        clang, source = Clang(), SourceContext(self.root, ["."])
        with clang.parse(file, ["-std=c++23"]) as tu:
            functions = function_cursors(clang, tu, source)
            self.assertEqual(clang.string(clang.getCursorSpelling(next(functions)[0])), "f")
            with patch.object(source, "absolute", side_effect=OSError("path resolution failed")):
                with self.assertRaisesRegex(OSError, "path resolution failed"):
                    list(functions)

    def test_generated_wrapper_tus_parse_in_scope_headers_without_annotations(self):
        generated = self.root / "build/checkheaders/api.hh.cc"
        generated.parent.mkdir(parents=True)
        generated.write_text('#include "api.hh"\nint generated_wrapper() { return 0; }\n')
        self.commands = [{"directory": str(self.root), "file": str(generated),
                          "arguments": ["clang++", "-Iinclude", "-c", str(generated)]}]
        self.write_commands()
        self.assertEqual(self.selected()["status"], "unexamined")
        profile = self.selected(parse_excluded_translation_units=True)
        self.assertEqual(profile["status"], "inventoried", profile)
        self.assertTrue(any(entry["qualified_name"] == "sample::concept_pick" for entry in profile["functions"]))
        self.assertFalse(any(entry["qualified_name"] == "generated_wrapper" for entry in profile["functions"]))
        self.assertEqual(profile["translation_units"][0]["translation_unit_annotation_exclusion"], "tests-apps-vendored-generated")

    def test_free_defaulted_comparison_and_deletion_come_from_own_declarations(self):
        source = self.root / "src/classification.cc"
        source.write_text('''
struct Equal { int value; friend bool operator==(const Equal&, const Equal&) = default; };
void forbidden(int) = delete;
const char* body_text(const char* text = "= delete") {
    struct Local { Local() = default; Local(const Local&) = delete; };
    return "= default";
}
''')
        self.commands = [{"directory": str(self.root), "file": str(source), "arguments": ["clang++", "-c", str(source)]}]
        self.write_commands()
        profile = self.selected()
        self.assertEqual(profile["status"], "inventoried", profile)
        names = self.by_name(profile)
        self.assertEqual(names["operator=="]["classification"], "defaulted")
        self.assertEqual(names["operator=="]["ownership"], "definition")
        self.assertEqual(names["forbidden"]["classification"], "deleted")
        self.assertEqual(names["forbidden"]["ownership"], "definition")
        self.assertEqual(names["body_text"]["classification"], "definition")

    def test_cpp26_deleted_function_reason(self):
        source = self.root / "src/reason.cc"
        source.write_text('void unavailable(int) = delete("use another overload");\n')
        self.commands = [{"directory": str(self.root), "file": str(source), "arguments": ["clang++", "-c", str(source)]}]
        self.write_commands()
        report = self.run_inventory(selected_profiles=["c++26-dev"])
        profile = next(item for item in report["profiles"] if item["id"] == "c++26-dev")
        self.assertEqual(profile["status"], "inventoried", profile)
        self.assertEqual(profile["functions"][0]["classification"], "deleted")

    def test_conversion_operators_share_discovery_identity_and_references(self):
        (self.root / "include/conversions.hh").write_text('''
#pragma once
struct Convert {
    explicit operator bool() const & noexcept { return true; }
    operator int() && { return 1; }
    operator double() const = delete;
    template<class T> explicit operator T*() const { return nullptr; }
    template<class T> operator T() const = delete;
};
struct Declared { explicit operator bool() const; };
template<class T> struct BoxConvert { explicit operator T() const noexcept { return T{}; } };
#define BOOL_CONVERSION explicit operator bool() const noexcept { return true; }
struct MacroConvert { BOOL_CONVERSION };
''')
        (self.root / "src/first.cc").write_text('''
#include "conversions.hh"
Declared::operator bool() const { return true; }
bool use(const Convert& value) { return static_cast<bool>(value); }
int* use_template(const Convert& value) { return static_cast<int*>(value); }
bool use_box(const BoxConvert<bool>& value) { return static_cast<bool>(value); }
''')
        (self.root / "src/second.cc").write_text('#include "conversions.hh"\n')
        for profile in self.run_inventory()["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            entries = profile["functions"]
            conversions = [entry for entry in entries if "::operator " in entry["qualified_name"]]
            self.assertEqual(len(conversions), 8)
            names = self.by_name(profile)
            boolean = names["Convert::operator bool"]
            self.assertEqual(boolean["kind"], "CXXConversion")
            self.assertEqual(boolean["signature"], "bool () const & noexcept")
            self.assertEqual(boolean["result_type"], "bool")
            self.assertTrue(boolean["qualifiers"]["const"])
            self.assertEqual(boolean["qualifiers"]["ref"], "&")
            self.assertEqual(names["Convert::operator int"]["qualifiers"]["ref"], "&&")
            self.assertEqual(names["Convert::operator double"]["classification"], "deleted")
            templates = [entry for entry in conversions if entry["kind"] == "FunctionTemplate"]
            self.assertEqual(len(templates), 2)
            self.assertEqual({entry["classification"] for entry in templates}, {"definition", "deleted"})
            self.assertTrue(all(entry["qualifiers"]["const"] for entry in templates))
            declared = names["Declared::operator bool"]
            self.assertEqual(declared["owner"]["file"], "src/first.cc")
            self.assertEqual(len(declared["declarations"]), 2)
            self.assertEqual(len(declared["translation_units"]), 2)
            self.assertEqual(names["MacroConvert::operator bool"]["macro_provenance"][0]["name"], "BOOL_CONVERSION")
            for name in ("use", "use_template", "use_box"):
                references = names[name]["references"]
                self.assertTrue(references)
                self.assertTrue(all(reference["id"] in {entry["id"] for entry in conversions}
                                    and not reference["external"] for reference in references))
        self.assert_source_cursor_bindings()

    def test_anonymous_context_paths_follow_physical_header_identity(self):
        (self.root / "src/net").mkdir()
        (self.root / "src/core").mkdir()
        (self.root / "src/net/shared.hh").write_text('''
#pragma once
template<class Visitor> void visit(Visitor&& visitor) {
    auto generic = [&](auto* value) { return visitor(*value); };
    int value = 0;
    generic(&value);
}
inline auto closure = [] { return 1; };
''')
        self.commands = []
        for directory, include in (("net", "shared.hh"), ("core", "../net/shared.hh")):
            file = self.root / f"src/{directory}/unit.cc"
            file.write_text(f'#include "{include}"\n')
            self.commands.append({"directory": str(self.root), "file": str(file),
                                  "arguments": ["clang++", "-c", str(file)]})
        self.write_commands()
        original_ids = None
        for profile in self.run_inventory()["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            lambdas = [entry for entry in profile["functions"] if entry["kind"] == "LambdaCallOperator"]
            self.assertEqual(len(lambdas), 2)
            for entry in lambdas:
                self.assertEqual(len(entry["translation_units"]), 2)
                self.assertNotIn("../", entry["qualified_name"])
                self.assertTrue(all(context.get("anonymous_anchor", {}).get("file", "src/net/shared.hh") == "src/net/shared.hh"
                                    for context in entry["contexts"]))
                observed = {observation["qualified_name"] for observation in entry["type_observations"]}
                self.assertEqual(len(observed), 2)
                self.assertTrue(any("/src/core/../net/shared.hh" in name for name in observed))
            identities = {entry["id"] for entry in profile["functions"]}
            if original_ids is None:
                original_ids = identities
            self.assertEqual(identities, original_ids)
        self.assert_source_cursor_bindings()
        self.commands = self.commands[:1]
        self.write_commands()
        self.assertEqual({entry["id"] for entry in self.selected()["functions"]}, original_ids)
        source = SourceContext(self.root, ["."])
        literal = f'Value<"(lambda at {self.root}/src/core/../net/shared.hh:3:20)">'
        self.assertEqual(source.normalize(literal), literal)

    def test_nested_macro_constraint_substitutions_have_distinct_stable_identities(self):
        for name, include in (("first", "../include/macro_constraints.hh"),
                              ("second", "../include/../include/macro_constraints.hh")):
            (self.root / f"src/{name}.cc").write_text(f'#include "{include}"\n')
        original_ids = None
        for profile in self.run_inventory()["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            entries = [entry for entry in profile["functions"] if entry["qualified_name"] == "nested_macro_constraint::f"]
            self.assertEqual(len(entries), 2)
            self.assertEqual(len({entry["id"] for entry in entries}), 2)
            for entry in entries:
                self.assertEqual(len(entry["declarations"]), 2)
                self.assertEqual(len(entry["translation_units"]), 2)
                self.assertEqual(entry["classification"], "definition")
            identities = {entry["id"] for entry in entries}
            if original_ids is None:
                original_ids = identities
            self.assertEqual(identities, original_ids)
        self.assert_source_cursor_bindings()
        header = self.root / "include/macro_constraints.hh"
        header.write_text(header.read_text().replace("return N;", "return N + 1;"))
        after = self.selected()
        self.assertEqual(after["status"], "inventoried", after)
        self.assertEqual({entry["id"] for entry in after["functions"]}, original_ids)

    def test_direct_macro_declaration_orders_share_constraint_identity(self):
        (self.root / "include/declaration.hh").write_text('''
#pragma once
template<class T> requires(sizeof(T) > 1) int f(T x);
template<class T> int h(T left) requires requires { left.left; };
template<class T, class Mapper> requires requires(T value, Mapper mapper) { mapper(value); } int local(Mapper mapper);
''')
        (self.root / "include/definition.hh").write_text('''
#pragma once
#define DEFINE_F template<class U> requires(sizeof(U) > 1) int f(U value) { return 0; }
#define DEFINE_H template<class V> int h(V right) requires requires { right.left; } { return 0; }
#define DEFINE_LOCAL template<class A, class B> requires requires(A item, B operation) { operation(item); } int local(B mapper) { return 0; }
DEFINE_F
DEFINE_H
DEFINE_LOCAL
''')
        self.commands = []
        sources = {'first': '#include "declaration.hh"\n#include "definition.hh"\n',
                   'second': '#include "../include/../include/definition.hh"\n',
                   'third': '#include "../include/declaration.hh"\n'}
        for name, text in sources.items():
            file = self.root / f"src/{name}.cc"
            file.write_text(text)
            self.commands.append({"directory": str(self.root), "file": str(file),
                                  "arguments": ["clang++", "-Iinclude", "-c", str(file)]})
        self.write_commands()
        identities = None
        for profile in self.run_inventory()["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            self.assertEqual(len(profile["functions"]), 3)
            for entry in profile["functions"]:
                self.assertEqual(len(entry["declarations"]), 2)
                self.assertEqual(len(entry["translation_units"]), 3)
                self.assertEqual(entry["classification"], "definition")
            actual = {entry["id"] for entry in profile["functions"]}
            identities = identities or actual
            self.assertEqual(actual, identities)
        self.assert_source_cursor_bindings()

    def test_macro_generated_specialization_retains_separate_annotation_identity(self):
        header = self.root / "include/specialization.hh"
        header.write_text('''
#pragma once
#define BOTH template<class T> int f(T) { return 0; } \\
             template<> int f<int>(int) { return 1; }
BOTH
#define DECL(PARAMETERS, TYPE) template<PARAMETERS> int g(TYPE) { return 0; }
#define GENS DECL(class U, U) DECL(, int)
GENS
inline int call_g() { return g(2.0); }
''')
        for name in ("first", "second"):
            (self.root / f"src/{name}.cc").write_text('#include "specialization.hh"\n')
        for profile in self.run_inventory()["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            entries = [entry for entry in profile["functions"] if entry["qualified_name"] == "f"]
            self.assertEqual(len(entries), 2)
            self.assertEqual({entry["kind"] for entry in entries}, {"FunctionTemplate", "FunctionDecl"})
            self.assertEqual(len({entry["id"] for entry in entries}), 2)
            self.assertEqual(len({entry["declarations"][0]["location"]["offset"] for entry in entries}), 1)
            self.assertEqual(len({entry["declarations"][0]["spelling_location"]["offset"] for entry in entries}), 2)
            self.assertTrue(all(entry["annotation_required"] and entry["ownership"] == "definition" for entry in entries))
            generated = [entry for entry in profile["functions"] if entry["qualified_name"] == "g"]
            self.assertEqual(len(generated), 2)
            self.assertEqual({entry["kind"] for entry in generated}, {"FunctionTemplate", "FunctionDecl"})
            primary = next(entry for entry in generated if entry["kind"] == "FunctionTemplate")
            call = self.by_name(profile)["call_g"]
            self.assertTrue(call["references"])
            self.assertTrue(all(reference["id"] == primary["id"] for reference in call["references"]))
        self.assert_source_cursor_bindings()

    def test_system_header_specializations_in_separate_namespace_blocks(self):
        header = self.root / "include/system.hh"
        header.write_text('''
#pragma GCC system_header
namespace library {
template<class T> int first(T) { return 1; }
template<> int first<int>(int);
}
namespace library {
template<class T> int second(T) { return 2; }
template<> int second<int>(int);
}
''')
        file = self.root / "src/first.cc"
        file.write_text('''#include "system.hh"
int use() { return library::first(1) + library::first(1.0)
                 + library::second(1) + library::second(1.0); }
''')
        self.commands = self.commands[:1]
        self.write_commands()
        profile = self.selected()
        self.assertEqual(profile["status"], "inventoried", profile)
        self.assertEqual(len(profile["functions"]), 1)
        references = profile["functions"][0]["references"]
        self.assertEqual(len({reference["id"] for reference in references}), 4)
        clang = Clang()
        source = SourceContext(self.root, (".",))
        with clang.parse(file, ["-I" + str(self.root / "include"), "-std=c++23"]) as tu:
            declarations = [child for namespace in clang.children(clang.getTranslationUnitCursor(tu.handle))
                            if clang.kind(namespace) == "Namespace"
                            for child in clang.children(namespace)
                            if clang.kind(child) in {"FunctionTemplate", "FunctionDecl"}]
            self.assertEqual(len(declarations), 4)
            expected = {canonical_identity(clang, declaration, source)[0] for declaration in declarations}
            self.assertEqual({reference["id"] for reference in references}, expected)
            specialized = [declaration for declaration in declarations if clang.kind(declaration) == "FunctionDecl"]
            self.assertEqual(len(specialized), 2)
            self.assertTrue(all(not clang.isCursorDefinition(declaration) for declaration in specialized))

    def test_standard_string_input_preserves_declaration_only_specialization(self):
        file = self.root / "src/first.cc"
        file.write_text('''#include <istream>
#include <string>
void read(std::istream& input, std::string& output) { input >> output; }
''')
        self.commands = self.commands[:1]
        self.write_commands()
        profile = self.selected()
        self.assertEqual(profile["status"], "inventoried", profile)
        entry = profile["functions"][0]
        self.assertEqual(entry["qualified_name"], "read")
        self.assertEqual(len({reference["id"] for reference in entry["references"]}), 1)
        self.assertTrue(all(reference["external"] for reference in entry["references"]))
        clang = Clang()
        with clang.parse(file, profile["translation_units"][0]["arguments"]) as tu:
            self.assertFalse(any(diagnostic["severity"] >= 3 for diagnostic in tu.diagnostics()))
            source = SourceContext(self.root, (".",))
            from cpp_contracts.inventory.extract import _source_nodes
            calls = [clang.getCursorReferenced(node) for node, owner, _ in _source_nodes(clang, tu, source)
                     if owner is not None and clang.kind(node) == "CallExpr"]
            self.assertEqual(len(calls), 1)
            selected = clang.getCanonicalCursor(calls[0])
            self.assertFalse(clang.isCursorDefinition(selected))
            self.assertEqual(entry["references"][0]["usr"], clang.string(clang.getCursorUSR(selected)))
            primary = clang.getSpecializedCursorTemplate(selected)
            self.assertNotEqual(clang.location(clang.getCursorLocation(primary)),
                                clang.location(clang.getCursorLocation(selected)))

    def test_macro_lambda_spelling_anchors_and_ambiguous_nested_expansions(self):
        header = self.root / "include/lambda_macros.hh"
        header.write_text('''
#pragma once
#define LAMBDAS inline auto one = [] { return 1; }; inline auto two = [] { return 2; };
LAMBDAS
''')
        for name in ("first", "second"):
            (self.root / f"src/{name}.cc").write_text('#include "lambda_macros.hh"\n')
        for profile in self.run_inventory()["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
            entries = profile["functions"]
            self.assertEqual(len(entries), 2)
            self.assertEqual(len({entry["id"] for entry in entries}), 2)
            self.assertTrue(all(any("spelling_anchor" in context for context in entry["contexts"]) for entry in entries))
        self.assert_source_cursor_bindings()
        header.write_text('''
#pragma once
#define INNER [] { return 1; }
#define LAMBDAS inline auto one = INNER; inline auto two = INNER;
LAMBDAS
''')
        profile = self.selected()
        self.assertEqual(profile["status"], "unsupported")
        self.assertIn("distinct canonical Clang declarations", profile["reason"])
        self.assertEqual(profile["functions"], [])

    def test_native_nul_arguments_are_rejected_before_allocation(self):
        clang = Clang()
        for path, arguments in ((self.root / "src/first.cc", ["-DVALUE=1\0junk"]),
                                (str(self.root / "src/first.cc") + "\0junk", [])):
            with patch.object(clang, "createIndex", wraps=clang.createIndex) as create:
                with self.assertRaisesRegex(ValueError, "NUL"):
                    clang.parse(path, arguments)
                create.assert_not_called()
        self.commands[0]["arguments"].append("-DVALUE=1\0junk")
        self.write_commands()
        with self.assertRaisesRegex(InventoryError, "NUL"):
            self.selected()

    def test_empty_driver_version_is_a_clean_environment_error(self):
        driver = self.root / "empty-driver"
        driver.write_text('#!/bin/sh\nexit 0\n')
        driver.chmod(0o755)
        output = self.root / "inventory.json"
        output.write_text("stale result")
        command = [sys.executable, "-m", "cpp_contracts.inventory", "--source-root", str(self.root),
                   "--compilation-database", str(self.database), "--profiles", str(ENVIRONMENT / "profiles.json"),
                   "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"), "--output", str(output)]
        result = subprocess.run(command, capture_output=True, text=True, timeout=30,
                                env={**os.environ, "CLANGXX": str(driver)})
        self.assertEqual(result.returncode, 2)
        self.assertIn("no version output", result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertFalse(output.exists())

    def test_post_parse_mutation_failure_closes_native_resources(self):
        clang = Clang()
        def fail():
            raise OSError("mutation failed")
        with patch.object(clang, "disposeTranslationUnit", wraps=clang.disposeTranslationUnit) as unit_dispose:
            with patch.object(clang, "disposeIndex", wraps=clang.disposeIndex) as index_dispose:
                with self.assertRaisesRegex(OSError, "mutation failed"):
                    with parsed_with_mutation(Clang.parse, clang, self.root / "src/first.cc",
                                              ["-I" + str(self.root / "include"), "-std=c++23"], fail):
                        self.fail("mutation failure must precede the yielded TU")
                unit_dispose.assert_called_once()
                index_dispose.assert_called_once()
                self.assertEqual(clang._unit_epochs, {})

    def test_defaulted_exception_inference_preserves_source_identity_and_observations(self):
        header = self.root / "include/deferred.hh"
        header.write_text('''
struct Member { Member() noexcept(MEMBER_NOTHROW) {} };
struct Deferred { Member member; Deferred() = default; virtual ~Deferred() = default; };
''')
        self.commands = []
        for name, body in (("declaration", ""), ("evaluation", "void use() { Deferred object; }")):
            file = self.root / f"src/{name}.cc"
            file.write_text('#include "deferred.hh"\n' + body)
            self.commands.append({"directory": str(self.root), "file": str(file),
                                  "arguments": ["clang++", "-Iinclude", "-DMEMBER_NOTHROW=0", "-c", str(file)]})
        for nothrow in (0, 1):
            for command in self.commands:
                command["arguments"][2] = f"-DMEMBER_NOTHROW={nothrow}"
            self.write_commands()
            for profile in self.run_inventory()["profiles"]:
                self.assertEqual(profile["status"], "inventoried", profile)
                entry = self.by_name(profile)["Deferred::Deferred"]
                self.assertTrue(entry["implicit_defaulted_exception"])
                self.assertEqual(entry["qualifiers"]["exception_specification"], 6)
                self.assertEqual(entry["canonical_signature"], "void ()")
                self.assertEqual(len(entry["translation_units"]), 2)
                observations = entry["type_observations"]
                self.assertEqual(len(observations), 2)
                self.assertEqual({item["exception_specification"] for item in observations}, {4 if nothrow else 5, 6})
                self.assertEqual({item["translation_unit"] for item in observations}, set(entry["translation_units"]))
        self.commands[0]["arguments"][2] = "-DMEMBER_NOTHROW=0"
        self.commands[1]["arguments"][2] = "-DMEMBER_NOTHROW=1"
        (self.root / "src/declaration.cc").write_text('#include "deferred.hh"\nvoid use2() { Deferred object; }')
        self.write_commands()
        profile = self.selected()
        self.assertEqual(profile["status"], "unsupported")
        self.assertIn("conflicting inferred exception specification", profile["reason"])
        self.assertEqual(profile["functions"], [])

    def test_explicit_macro_defaulted_exception_differences_are_rejected(self):
        (self.root / "include/explicit.hh").write_text(
            '#define EXCEPTION noexcept(NOTHROW)\nstruct Explicit { Explicit() EXCEPTION = default; };\n')
        self.commands = []
        for value in (0, 1):
            file = self.root / f"src/explicit{value}.cc"
            file.write_text('#include "explicit.hh"\nvoid use() { Explicit object; }\n')
            self.commands.append({"directory": str(self.root), "file": str(file),
                                  "arguments": ["clang++", "-Iinclude", f"-DNOTHROW={value}", "-c", str(file)]})
        self.write_commands()
        profile = self.selected()
        self.assertEqual(profile["status"], "unsupported")
        self.assertIn("conflicting defaulted declaration type", profile["reason"])
        self.assertEqual(profile["functions"], [])

    def test_valid_json_malformed_input_shapes_and_quoting_return_input_error(self):
        profile_file, database = self.root / "profiles.json", self.root / "commands.json"
        original_profile = json.loads((ENVIRONMENT / "profiles.json").read_text())
        variants = [([], self.commands), ({**original_profile, "modes": []}, self.commands),
                    ({**original_profile, "modes": {"dev": [None]}}, self.commands),
                    (original_profile, [{"directory": str(self.root), "file": "src/first.cc",
                                         "command": "clang++ 'unterminated"}])]
        output = self.root / "build/inventory.json"
        for profile, commands in variants:
            with self.subTest(profile=profile, commands=commands):
                profile_file.write_text(json.dumps(profile))
                database.write_text(json.dumps(commands))
                command = [sys.executable, "-m", "cpp_contracts.inventory", "--source-root", str(self.root),
                           "--compilation-database", str(database), "--profiles", str(profile_file),
                           "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"), "--output", str(output)]
                result = subprocess.run(command, capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("inventory:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
