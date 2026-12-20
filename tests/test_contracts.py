"""Integration fixtures use the original pinned Clang AST and real comments."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.contracts.sidecars import selector, stub
from cpp_contracts.inventory import inventory


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class ContractTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        shutil.copytree(Path(__file__).parent / "fixtures/contracts", self.root, dirs_exist_ok=True)
        self.database = self.root / "compile_commands.json"
        self.database.write_text(json.dumps([{"directory": str(self.root), "file": "api.cc", "arguments": ["clang++", "-I.", "-c", "api.cc"]}]))
        self.report = self.inventory()
        self.entries = self.report["profiles"][0]["functions"]
        self.assertEqual(self.report["profiles"][0]["status"], "inventoried", self.report)
        scaffold(self.report)

    def inventory(self):
        return inventory(self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])

    def entry(self, name):
        return next(e for e in self.entries if e["qualified_name"] == name)

    def annotate(self, entry, comments):
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        text = path.read_text()
        declaration = stub(entry)[0]
        path.write_text(text.replace("//@ status pending\n" + declaration, "//@ status ready\n" + comments + "\n" + declaration))

    def errors(self, report):
        return {d["code"] for d in report["diagnostics"]}

    def test_scaffold_rebinds_all_constructs_without_bodies(self):
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        self.assertEqual(len(result["contracts"]), len(self.entries))
        self.assertEqual(sum(e["kind"] == "LambdaCallOperator" for e in self.entries), 3)
        self.assertTrue(any(e["macro_provenance"] for e in self.entries))
        secret = self.entry("sample::Counter::secret")
        self.assertTrue(stub(secret)[1])
        self.assertIn("& self", stub(secret)[0])
        self.assertEqual(self.entry("sample::overloaded")["owner"]["file"], "api.cc")
        self.assertEqual(self.entry("sample::declaration_only")["ownership"], "declaration")
        for path in self.root.glob("*.contracts.hpp"):
            self.assertNotIn("return ", path.read_text())
            compiled = subprocess.run(["clang++", "-std=c++23", "-fsyntax-only", "-x", "c++", str(path)], capture_output=True, text=True, timeout=30)
            self.assertEqual(compiled.returncode, 0, compiled.stderr)
        self.assertEqual(scaffold(self.report), [])

    def test_private_fields_pure_calls_snapshots_and_parent_arithmetic(self):
        for name in ("sample::Counter::is_closed", "sample::Counter::get_count"):
            entry = self.entry(name)
            path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
            path.write_text(path.read_text().replace("//@ status pending\n" + stub(entry)[0], "//@ status pending\n//@ pure\n" + stub(entry)[0]))
        self.annotate(self.entry("sample::Counter::enter"), "\n".join([
            "//@ model on_owner_shard(self) -> bool = true", "//@ requires on_owner_shard(self)",
            "//@ ensures result == !old(self.is_closed())", "//@ ensures self.is_closed() == old(self.is_closed())",
            "//@ ensures self.get_count() ==", "//@     old(self.get_count()) + (result ? 1 : 0)",
            "//@ throws false", "//@ modifies self.count", "//@ ghost owns(self)"]))
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        contract = next(c for c in result["contracts"] if c["target_id"] == self.entry("sample::Counter::enter")["id"])
        predicate = contract["predicates"]["ensures"][2]
        self.assertEqual(predicate["right"]["domain"], "mathematical")
        self.assertEqual(predicate["right"]["left"]["op"], "to-math")
        self.assertEqual(contract["proof_status"], "unproved")

    def test_invalid_predicates_compile_but_linter_rejects(self):
        entry = self.entry("sample::Counter::enter")
        self.annotate(entry, "//@ requires old(self.count) == 0\n//@ ensures nonexistent == result\n//@ throws false\n//@ modifies result")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        compiled = subprocess.run(["clang++", "-std=c++23", "-fsyntax-only", "-x", "c++", str(path)], capture_output=True, timeout=30)
        self.assertEqual(compiled.returncode, 0)
        result = lint(self.report)
        self.assertIn("invalid-predicate", self.errors(result))
        diagnostic = next(d for d in result["diagnostics"] if d["code"] == "invalid-predicate")
        requires_line = next(i + 1 for i, line in enumerate(path.read_text().splitlines()) if line.startswith("//@ requires old("))
        self.assertEqual(diagnostic["source"]["line"], requires_line)

    def test_missing_duplicate_detached_and_stale_diagnostics(self):
        entry = self.entry("sample::Counter::enter")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        original = path.read_text()
        path.write_text(original.replace(stub(entry)[0], "void unrelated();"))
        self.assertTrue({"missing", "stale"} <= self.errors(lint(self.report)))
        path.write_text(original + "\n//@ requires true\n")
        self.assertIn("detached", self.errors(lint(self.report)))
        text = original[original.index("//@ target " + selector(entry)):]
        text = text[:text.index(stub(entry)[0]) + len(stub(entry)[0])]
        path.write_text(original + "\n" + text)
        self.assertIn("duplicate", self.errors(lint(self.report)))
        path.write_text(original)
        source = self.root / "api.cc"
        source.write_text(source.read_text().replace("definition_name + 1", "definition_name + 2"))
        self.assertIn("stale-inventory", self.errors(lint(self.report)))
        self.assertIn("stale", self.errors(lint(self.inventory())))

    def test_constrained_target_without_context_is_ambiguous(self):
        entry = self.entry("sample::constrained")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        path.write_text("//@ target " + selector(entry) + "\n//@ status pending\n" + stub(entry)[0] + "\n")
        self.assertIn("ambiguous", self.errors(lint(self.report)))

    def test_loop_index_named_predicates_and_machine_domain(self):
        self.annotate(self.entry("sample::Counter::loop"), "//@ requires true\n//@ ensures self.count >= old(self.count)\n//@ throws false\n//@ modifies self.count\n//@ loop-invariant 0 : self.count >= 0")
        self.annotate(self.entry("sample::Counter::index"), "//@ antt valid(values, position) -> bool\n//@ requires valid(values, position)\n//@ ensures result == old(values[position])\n//@ ensures machine(position + 1) > position\n//@ throws false\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        index = next(c for c in result["contracts"] if c["target_id"] == self.entry("sample::Counter::index")["id"])
        predicate = index["predicates"]["ensures"][1]
        self.assertEqual(predicate["left"]["value"]["domain"], "machine")
        self.assertTrue(predicate["left"]["value"]["obligations"])

    def test_type_invariants_and_handwritten_proof_path(self):
        path = self.root / "api.hh.contracts.hpp"
        lines = path.read_text().splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ type ") and json.loads(line.removeprefix("//@ type "))["cpp"] == "sample::Counter":
                lines[index] += "\n//@ invariant self.count >= 0\n//@ ghost owns(self)\n//@ proof counter.antt"
        path.write_text("\n".join(lines) + "\n")
        (self.root / "counter.antt").write_text("-- Handwritten proof input; checked by the downstream proof backend.\n")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        self.assertTrue(any(t["predicates"]["invariant"] for t in result["types"]))

    def test_exception_outcome_and_type_model_used_by_member(self):
        self.annotate(self.entry("sample::fail"), "//@ requires true\n//@ ensures false\n//@ throws sample::Error : exception.code == 1\n//@ modifies nothing")
        path = self.root / "api.hh.contracts.hpp"
        text = path.read_text()
        lines = text.splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ type ") and json.loads(line.removeprefix("//@ type "))["cpp"] == "sample::Counter":
                lines[index] += "\n//@ model owner(self) -> bool = self.count >= 0"
        path.write_text("\n".join(lines) + "\n")
        self.annotate(self.entry("sample::Counter::enter"), "//@ requires owner(self)\n//@ ensures true\n//@ throws false\n//@ modifies self.count")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        failure = next(c for c in result["contracts"] if c["target_id"] == self.entry("sample::fail")["id"])
        self.assertEqual(failure["predicates"]["throws"][0]["exception_type"]["cpp"], "sample::Error")

    def test_each_invalid_predicate_rejected_independently(self):
        entry = self.entry("sample::Counter::enter")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        original = path.read_text()
        for requires, ensures, throws, modifies in [
            ("1", "true", "false", "nothing"),
            ("true", "old(result) == true", "false", "nothing"),
            ("true", "self.is_closed()", "false", "nothing"),
            ("true", "machine(1) == 1", "false", "nothing"),
            ("true", "self.missing == 1", "false", "nothing"),
            ("true", "true", "result", "nothing"),
            ("true", "true", "sample::Missing : true", "nothing"),
            ("true", "true", "false", "self.count + 1"),
        ]:
            with self.subTest(requires=requires, ensures=ensures, throws=throws, modifies=modifies):
                path.write_text(original)
                self.annotate(entry, f"//@ requires {requires}\n//@ ensures {ensures}\n//@ throws {throws}\n//@ modifies {modifies}")
                self.assertIn("invalid-predicate", self.errors(lint(self.report)))

    def test_all_declared_profiles_rebind_and_cli_invalidates_stale_output(self):
        report = inventory(self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        for path in self.root.glob("*.contracts.hpp"):
            path.unlink()
        scaffold(report)
        result = lint(report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        self.assertEqual(len({c["profile_id"] for c in result["contracts"]}), 6)
        source = self.root / "build/inventory.json"
        source.parent.mkdir()
        source.write_text(json.dumps(report))
        output = self.root / "build/lint.json"
        command = [sys.executable, "-m", "cpp_contracts.contracts", "lint", "--inventory", str(source), "--output", str(output)]
        completed = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(completed.returncode, 0, completed.stderr)
        self.assertEqual(json.loads(output.read_text())["status"], "passed")
        source.write_text("bad json")
        failed = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(failed.returncode, 2)
        self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
