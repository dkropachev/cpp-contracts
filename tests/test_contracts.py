"""Integration fixtures use the original pinned Clang AST and real comments."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import SourceError, canonical_record_identity, lint, scaffold
from cpp_contracts.contracts.sidecars import selector, stub
from cpp_contracts.contracts.source import parameter_names, source_types
from cpp_contracts.inventory import SourceContext, driver_identity, inventory
from cpp_contracts.inventory.clang import Clang


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class ContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # The inventory and compile commands bind absolute paths. Build once at
        # the path each test will use, then put the pristine tree out of reach
        # of source mutations and generated CLI outputs.
        directory = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cls.root = directory / "source"
        shutil.copytree(Path(__file__).parent / "fixtures/contracts", cls.root)
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "api.cc",
                                             "arguments": ["clang++", "-I.", "-c", "api.cc"]}]))
        report = cls.inventory()
        if report["profiles"][0]["status"] != "inventoried":
            raise AssertionError(report)
        scaffold(report)
        cls._initial_report = json.dumps(report)
        cls._template = cls.root.rename(directory / "template")

    def setUp(self):
        shutil.copytree(self._template, self.root)
        self.addCleanup(shutil.rmtree, self.root)
        self.report = json.loads(self._initial_report)
        self.entries = self.report["profiles"][0]["functions"]

    @classmethod
    def inventory(cls):
        return inventory(cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])

    def entry(self, name):
        return next(e for e in self.entries if e["qualified_name"] == name)

    def annotate(self, entry, comments):
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        text = path.read_text()
        declaration = stub(entry)[0]
        path.write_text(text.replace("//@ status pending\n" + declaration, "//@ status ready\n" + comments + "\n" + declaration))

    def errors(self, report):
        return {d["code"] for d in report["diagnostics"]}

    def pure(self, entry):
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        path.write_text(path.read_text().replace("//@ status pending\n" + stub(entry)[0], "//@ status pending\n//@ pure\n" + stub(entry)[0]))

    def rescan(self):
        self.report = self.inventory()
        self.entries = self.report["profiles"][0]["functions"]
        for path in self.root.glob("*.contracts.hpp"):
            path.unlink()
        scaffold(self.report)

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
            self.pure(self.entry(name))
        self.annotate(self.entry("sample::Counter::enter"), "\n".join([
            "//@ model on_owner_shard(self) -> bool = true", "//@ requires on_owner_shard(self)",
            "//@ ensures result == !old(self.is_closed())", "//@ ensures self.is_closed() == old(self.is_closed())",
            "//@ ensures self.get_count() ==", "//@    old(self.get_count()) + (result ? 1 : 0)",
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

    def test_lint_formats_each_selector_once_across_sidecars(self):
        with patch("cpp_contracts.contracts.sidecars.selector", wraps=selector) as formatted:
            result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        self.assertCountEqual([call.args[0]["id"] for call in formatted.call_args_list],
                              [entry["id"] for entry in self.entries])

    def test_selector_diagnostics_distinguish_missing_and_invalid_bindings(self):
        entry = self.entry("sample::Counter::enter")
        unique = selector(entry)
        ambiguous = selector(self.entry("sample::constrained"))
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        # A valid binding must still match its own target, even if another target exists.
        text = path.read_text().replace("//@ target " + unique, "//@ target " + ambiguous)
        path.write_text(text + f"""
//@ target absent()
void absent();
//@ target {unique}
void unique();
//@ target {ambiguous}
void ambiguous();
//@ target {ambiguous}
//@ bind {{}}
void invalid();
""")
        with patch("cpp_contracts.contracts.sidecars.selector", wraps=selector) as formatted:
            result = lint(self.report)
        errors = result["diagnostics"]
        self.assertEqual([d["code"] for d in errors], ["stale", "stale", "stale", "ambiguous", "stale", "missing"])
        self.assertIn("full signature, template context", errors[0]["message"])
        self.assertIn("does not identify", errors[1]["message"])
        self.assertIn("one generated canonical binding is required", errors[2]["message"])
        self.assertEqual(errors[-1]["target_id"], entry["id"])
        self.assertEqual(formatted.call_count, len(self.entries))

    def test_constrained_target_without_context_is_ambiguous(self):
        entry = self.entry("sample::constrained")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        path.write_text("//@ target " + selector(entry) + "\n//@ status pending\n" + stub(entry)[0] + "\n")
        self.assertIn("ambiguous", self.errors(lint(self.report)))

    def test_type_recovery_reuses_body_children_without_changing_loop_owners(self):
        (self.root / "api.cc").write_text("""void outer(int);
void outer(int n) {
    for (int i = 0; i < n; ++i) {
        while (n > 0) --n;
    }
    auto local = [] { while (false) {} };
    do { ++n; } while (n < 1);
}
""")
        report = self.inventory()
        entries = report["profiles"][0]["functions"]
        outer = next(e for e in entries if e["qualified_name"] == "outer")
        local = next(e for e in entries if e["kind"] == "LambdaCallOperator")
        children = Clang.children
        visits = 0

        def count_children(clang, cursor):
            nonlocal visits
            if clang.kind(cursor) == "ForStmt":
                visits += 1
            return children(clang, cursor)

        with patch.object(Clang, "children", count_children):
            metadata = source_types(report)
            full_visits = visits
            visits = 0
            # Only the function root fits. Discovery must still find the lambda.
            with patch("cpp_contracts.contracts.source._REPLAY_LIMIT", 1):
                self.assertEqual(source_types(report), metadata)
            self.assertEqual(visits, full_visits + 1)
        functions = metadata["c++23-dev"]["functions"]
        self.assertEqual([loop["line"] for loop in functions[outer["id"]]["loops"]], [3, 4, 7])
        self.assertEqual([loop["line"] for loop in functions[local["id"]]["loops"]], [6])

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

    def test_public_record_identity_joins_aliases_templates_and_typed_invariants(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text() + """
namespace identity_join {
namespace left { struct Node { int payload; }; }
namespace right { struct Node { int payload; }; }
template<class T> struct Box { T value; };
using Alias = left::Node;
inline Alias alias_probe{};
inline const left::Node const_probe{};
inline left::Node original_probe{};
inline right::Node other_probe{};
inline Box<int> int_probe{};
inline Box<long> long_probe{};
inline int scalar_probe = 0;
void consume(Alias, Box<int>, Box<long>);
}
""")
        self.rescan()
        clang = Clang()
        context = SourceContext(self.root, (".",))
        command = self.report["profiles"][0]["translation_units"][0]
        identities = {}
        with clang.parse(self.root / command["file"], command["arguments"]) as tu:
            def visit(cursor):
                name = clang.string(clang.getCursorSpelling(cursor))
                if clang.kind(cursor) == "VarDecl" and name.endswith("_probe"):
                    if name == "scalar_probe":
                        with self.assertRaises(SourceError):
                            canonical_record_identity(clang, clang.getCursorType(cursor), context)
                    else:
                        identities[name] = canonical_record_identity(clang, clang.getCursorType(cursor), context)
                for child in clang.children(cursor):
                    visit(child)
            visit(clang.getTranslationUnitCursor(tu.handle))
        # Returned identities remain ordinary data after their TU is disposed.
        self.assertEqual(identities["alias_probe"], identities["const_probe"])
        self.assertEqual(identities["alias_probe"], identities["original_probe"])
        self.assertEqual(len({identities[n]["id"] for n in ("original_probe", "other_probe", "int_probe", "long_probe")}), 4)
        self.assertNotEqual(identities["int_probe"]["usr"], identities["long_probe"]["usr"])
        records = source_types(self.report)["c++23-dev"]["records"]
        for identity in identities.values():
            self.assertEqual(identity, {key: records[identity["id"]][key] for key in ("id", "usr", "cpp")})
        original = identities["original_probe"]
        path = self.root / "api.hh.contracts.hpp"
        lines = path.read_text().splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ type ") and json.loads(line.removeprefix("//@ type "))["id"] == original["id"]:
                lines[index] += "\n//@ invariant self.payload >= 0\n//@ ghost owns(self)"
        path.write_text("\n".join(lines) + "\n")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        typed = next(t for t in result["types"] if t["type_id"] == original["id"])
        self.assertEqual(typed["usr"], original["usr"])
        self.assertTrue(typed["predicates"]["invariant"])
        self.assertTrue(typed["predicates"]["ghost"])
        self.assertEqual(typed["proof_status"], "unproved")

    def test_exception_outcome_and_type_model_used_by_member(self):
        self.annotate(self.entry("sample::fail"), "//@ requires true\n//@ ensures false\n//@ throws sample::Error : exception.code == 1\n//@ modifies nothing")
        path = self.root / "api.hh.contracts.hpp"
        text = path.read_text()
        lines = text.splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ type ") and json.loads(line.removeprefix("//@ type "))["cpp"] == "sample::Counter":
                lines[index] += "\n//@ antt owner_shard(self) -> bool\n//@ model owner(self) -> bool = owner_shard(self) && self.count >= 0"
        path.write_text("\n".join(lines) + "\n")
        self.annotate(self.entry("sample::Counter::enter"), "//@ model local_owner(self) -> bool = owner(self)\n//@ requires local_owner(self)\n//@ ensures true\n//@ throws false\n//@ modifies self.count")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        failure = next(c for c in result["contracts"] if c["target_id"] == self.entry("sample::fail")["id"])
        self.assertEqual(failure["predicates"]["throws"][0]["exception_type"]["cpp"], "sample::Error")

    def test_scalar_exception_payloads_use_original_ast_widths_and_boolean_predicates(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text() + """
namespace scalar_exceptions {
using Payload = unsigned int;
inline void cancelled() { throw Payload{64}; }
inline void abandoned() { throw 63u; }
inline void wide() { throw 18446744073709551615ull; }
inline void flag() { throw true; }
struct Convertible { explicit operator bool() const noexcept { return true; } };
}
""")
        self.rescan()
        for name, clause in (
            ("cancelled", "unsigned int : exception == 64"),
            ("abandoned", "unsigned   int : exception == 63"),
            ("wide", "unsigned long long : exception == 18446744073709551615"),
            ("flag", "bool : exception == true"),
        ):
            self.annotate(self.entry("scalar_exceptions::" + name),
                          "//@ requires true\n//@ ensures false\n//@ throws " + clause + "\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        for name, bits, signed, cpp in (("cancelled", 32, False, "unsigned int"),
                                        ("abandoned", 32, False, "unsigned int"),
                                        ("wide", 64, False, "unsigned long long"),
                                        ("flag", 1, False, "bool")):
            target = self.entry("scalar_exceptions::" + name)["id"]
            contract = next(c for c in result["contracts"] if c["target_id"] == target)
            outcome = contract["predicates"]["throws"][0]
            expected = {"kind": "bool" if name == "flag" else "integer", "bits": bits, "signed": signed, "cpp": cpp}
            self.assertEqual(outcome["exception_type"], expected)
            value = outcome["left"]
            if name != "flag":
                self.assertEqual(value["op"], "to-math")
                self.assertEqual(value["type"], {"kind": "mathematical-integer"})
                value = value["value"]
            self.assertEqual(value["type"], expected)
            self.assertEqual(value["name"], "exception")
            self.assertEqual(contract["proof_status"], "unproved")
        entry = self.entry("scalar_exceptions::cancelled")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        original = path.read_text()
        for clause in ("unsigned int : exception", "unsigned int : exception.payload == 64",
                       "unsigned int : exception == true", "Unknown : exception == 64",
                       "float : exception == 64", "unsigned : exception == 64"):
            with self.subTest(clause=clause):
                path.write_text(original.replace("throws unsigned int : exception == 64", "throws " + clause))
                failure = lint(self.report)
                diagnostic = next(d for d in failure["diagnostics"] if d["code"] == "invalid-predicate")
                self.assertEqual(diagnostic["source"]["file"], path.name)
                self.assertIn("throws", path.read_text().splitlines()[diagnostic["source"]["line"] - 1])
        path.write_text(original)

    def test_same_version_driver_changes_invalidate_revalidation_and_sidecar_bindings(self):
        executable = self.root / "clang-wrapper"
        original = driver_identity()["path"]
        executable.write_text('#!/bin/sh\nexec "' + original + '" "$@"\n')
        executable.chmod(0o755)
        native_version = subprocess.run([original, "--version"], check=True, capture_output=True).stdout
        with patch.dict(os.environ, {"CLANGXX": str(executable)}):
            self.assertEqual(subprocess.run([str(executable), "--version"], check=True, capture_output=True).stdout, native_version)
            self.assertIn("stale-inventory", self.errors(lint(self.report)))
            self.rescan()
            self.assertEqual(lint(self.report)["status"], "passed")
            executable.write_text(executable.read_text() + "# changed same-version driver file\n")
            self.assertEqual(subprocess.run([str(executable), "--version"], check=True, capture_output=True).stdout, native_version)
            self.assertIn("stale-inventory", self.errors(lint(self.report)))
            fresh = self.inventory()
            self.assertEqual(fresh["profiles"][0]["functions"][0]["source_fingerprint"], self.report["profiles"][0]["functions"][0]["source_fingerprint"])
            self.assertIn("stale", self.errors(lint(fresh)))

    def test_symbolic_models_preserve_distinct_original_template_parameters(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text() + "\nnamespace sample { template<class T, class U> void distinct(T x, U y) {} }\n")
        self.rescan()
        entry = self.entry("sample::distinct")
        self.annotate(entry, "//@ model accepts(x) -> bool = x == x\n//@ requires accepts(x)\n//@ ensures y == y\n//@ throws false\n//@ modifies nothing")
        self.assertEqual(lint(self.report)["status"], "passed")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        original = path.read_text()
        for before, after in (("requires accepts(x)", "requires accepts(y)"), ("ensures y == y", "ensures x == y")):
            with self.subTest(after=after):
                path.write_text(original.replace(before, after))
                self.assertIn("invalid-predicate", self.errors(lint(self.report)))

    def test_pure_reference_receivers_preserve_constness_and_value_category(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text().replace("    Counter copy() const", "    Counter& alias() { return *this; }\n    const Counter& view() const { return *this; }\n    Counter&& moved() { return static_cast<Counter&&>(*this); }\n    int const_get() const & { return 3; }\n    int mut_get() { return 4; }\n    Counter copy() const"))
        self.rescan()
        getters = [e for e in self.entries if e["qualified_name"] == "sample::Counter::get"]
        for entry in getters:
            self.pure(entry)
        for name in ("alias", "view", "moved", "const_get", "mut_get"):
            self.pure(self.entry("sample::Counter::" + name))
        target = self.entry("sample::Counter::enter")
        self.annotate(target, "//@ requires true\n//@ ensures self.alias().get() == 1\n//@ ensures self.moved().get() == 2\n//@ ensures self.view().const_get() == 3\n//@ ensures (true ? self.alias() : self.alias()).get() == 1\n//@ ensures old(self.view()).const_get() == 3\n//@ throws false\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        typed = next(c for c in result["contracts"] if c["target_id"] == target["id"])
        calls = [e["left"]["value"] for e in typed["predicates"]["ensures"]]
        self.assertEqual(calls[0]["dependency"], next(e["id"] for e in getters if e["qualifiers"]["ref"] == "&"))
        self.assertEqual(calls[1]["dependency"], next(e["id"] for e in getters if e["qualifiers"]["ref"] == "&&"))
        self.assertTrue(calls[0]["self"]["lvalue"])
        self.assertTrue(calls[2]["self"]["readonly"])
        self.assertEqual(calls[3]["dependency"], calls[0]["dependency"])
        self.assertTrue(calls[4]["self"]["readonly"])
        path = self.root / (target["owner"]["file"] + ".contracts.hpp")
        original = path.read_text()
        for expression in ("self.view().mut_get() == 4", "old(self.view()).mut_get() == 4",
                           "(true ? self.alias() : self.view()).mut_get() == 4"):
            with self.subTest(expression=expression):
                path.write_text(original.replace("self.view().const_get() == 3", expression))
                self.assertIn("invalid-predicate", self.errors(lint(self.report)))

    def test_pointer_constness_distinguishes_object_from_pointee(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text() + "\nnamespace sample { inline void pointer_slots(int *const *fixed, const int **writable) {} }\n")
        self.rescan()
        entry = self.entry("sample::pointer_slots")
        self.annotate(entry, "//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies writable[0]\n//@ modifies fixed[0][0]")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        path.write_text(path.read_text().replace("modifies writable[0]", "modifies fixed[0]"))
        self.assertIn("invalid-predicate", self.errors(lint(self.report)))

    def test_result_receivers_preserve_original_return_reference_category(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text() + """
namespace sample {
inline Counter& acquire(Counter& value) { return value; }
inline Counter&& acquire_move(Counter& value) { return static_cast<Counter&&>(value); }
inline Counter acquire_copy(Counter value) { return value; }
inline const Counter& acquire_const(const Counter& value) { return value; }
}
""")
        self.rescan()
        getters = [e for e in self.entries if e["qualified_name"] == "sample::Counter::get"]
        for entry in getters:
            self.pure(entry)
        for name, expected in (("acquire", 1), ("acquire_move", 2), ("acquire_copy", 2), ("acquire_const", 1)):
            self.annotate(self.entry("sample::" + name), f"//@ requires true\n//@ ensures result.get() == {expected}\n//@ throws false\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        for name, ref in (("acquire", "&"), ("acquire_move", "&&"), ("acquire_copy", "&&"), ("acquire_const", "&")):
            target = self.entry("sample::" + name)["id"]
            contract = next(c for c in result["contracts"] if c["target_id"] == target)
            call = contract["predicates"]["ensures"][0]["left"]["value"]
            self.assertEqual(call["dependency"], next(e["id"] for e in getters if e["qualifiers"]["ref"] == ref))
            self.assertEqual(call["self"]["lvalue"], ref == "&")

    def test_purity_permission_does_not_change_original_overload_selection(self):
        header = self.root / "api.hh"
        header.write_text(header.read_text().replace("    Counter copy() const", "    int observe() { return 4; }\n    int observe() const { return 5; }\n    Counter copy() const"))
        self.rescan()
        observers = [e for e in self.entries if e["qualified_name"] == "sample::Counter::observe"]
        const = next(e for e in observers if e["qualifiers"]["const"])
        mutable = next(e for e in observers if not e["qualifiers"]["const"])
        self.pure(const)
        entry = self.entry("sample::Counter::enter")
        self.annotate(entry, "//@ requires true\n//@ ensures self.observe() == 5\n//@ throws false\n//@ modifies nothing")
        self.assertIn("invalid-predicate", self.errors(lint(self.report)))
        self.pure(mutable)
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        path.write_text(path.read_text().replace("self.observe() == 5", "self.observe() == 4"))
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        contract = next(c for c in result["contracts"] if c["target_id"] == entry["id"])
        self.assertEqual(contract["predicates"]["ensures"][0]["left"]["value"]["dependency"], mutable["id"])
        getters = [e for e in self.entries if e["qualified_name"] == "sample::Counter::get"]
        self.pure(next(e for e in getters if e["qualifiers"]["ref"] == "&"))
        self.pure(self.entry("sample::Counter::copy"))
        path.write_text(path.read_text().replace("self.observe() == 4", "self.copy().get() == 1"))
        self.assertIn("invalid-predicate", self.errors(lint(self.report)))
        rvalue = next(e for e in getters if e["qualifiers"]["ref"] == "&&")
        self.pure(rvalue)
        path.write_text(path.read_text().replace("self.copy().get() == 1", "self.copy().get() == 2"))
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        contract = next(c for c in result["contracts"] if c["target_id"] == entry["id"])
        self.assertEqual(contract["predicates"]["ensures"][0]["left"]["value"]["dependency"], rvalue["id"])

    def test_handwritten_proof_symlink_cannot_escape_adjacent_directory(self):
        entry = self.entry("sample::Counter::enter")
        self.annotate(entry, "//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n//@ proof linked.antt")
        proofs = self.root / "other"
        proofs.mkdir()
        (proofs / "external.antt").write_text("-- unproved input outside adjacent directory\n")
        (self.root / "linked.antt").symlink_to(proofs / "external.antt")
        result = lint(self.report)
        self.assertIn("invalid-predicate", self.errors(result))
        (self.root / "linked.antt").unlink()
        (self.root / "local.antt").write_text("-- adjacent unproved input\n")
        (self.root / "linked.antt").symlink_to(self.root / "local.antt")
        self.assertEqual(lint(self.report)["status"], "passed")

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

    def test_incomplete_predicates_have_source_diagnostics(self):
        entry = self.entry("sample::Counter::enter")
        path = self.root / (entry["owner"]["file"] + ".contracts.hpp")
        original = path.read_text()
        for expression in ("", "true &&", "self.", "old(", "(true", "true ? true :", "self.values["):
            with self.subTest(expression=expression):
                path.write_text(original)
                self.annotate(entry, f"//@ requires {expression}\n//@ ensures true\n//@ throws false\n//@ modifies nothing")
                result = lint(self.report)
                self.assertEqual(result["status"], "failed")
                diagnostic = next(d for d in result["diagnostics"] if d["code"] == "invalid-predicate")
                self.assertEqual(diagnostic["source"]["file"], path.name)
                self.assertIn("requires", path.read_text().splitlines()[diagnostic["source"]["line"] - 1])
        source = self.root / "build/inventory.json"
        source.parent.mkdir()
        source.write_text(json.dumps(self.report))
        output = source.parent / "lint.json"
        completed = subprocess.run([sys.executable, "-m", "cpp_contracts.contracts", "lint", "--inventory", str(source), "--output", str(output)], capture_output=True, text=True, timeout=30)
        self.assertEqual(completed.returncode, 1, completed.stderr)
        self.assertNotIn("Traceback", completed.stderr)
        self.assertIn("invalid-predicate", self.errors(json.loads(output.read_text())))

    def test_synthetic_parameter_names_preserve_original_types(self):
        for name in ("sample::unnamed", "sample::reserved"):
            entry = self.entry(name)
            names = parameter_names(entry["parameters"])
            self.assertEqual(len(set(names)), len(names))
            self.assertTrue(names[0].endswith("_"))
            self.annotate(entry, f"//@ requires {names[1]}\n//@ ensures {names[0]} >= 0\n//@ throws false\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        for path in self.root.glob("*.contracts.hpp"):
            compiled = subprocess.run(["clang++", "-std=c++23", "-fsyntax-only", "-x", "c++", str(path)], capture_output=True, text=True, timeout=30)
            self.assertEqual(compiled.returncode, 0, compiled.stderr)

    def test_pure_member_calls_resolve_original_receiver_qualifiers(self):
        getters = [e for e in self.entries if e["qualified_name"] == "sample::Counter::get"]
        lvalue = next(e for e in getters if e["qualifiers"]["ref"] == "&")
        rvalue = next(e for e in getters if e["qualifiers"]["ref"] == "&&")
        self.pure(rvalue)
        self.annotate(self.entry("sample::Counter::enter"), "//@ requires true\n//@ ensures self.get() == 1\n//@ throws false\n//@ modifies nothing")
        self.assertIn("invalid-predicate", self.errors(lint(self.report)))
        self.pure(lvalue)
        self.pure(self.entry("sample::Counter::copy"))
        self.annotate(self.entry("sample::Counter::is_closed"), "//@ requires true\n//@ ensures self.get() == 1\n//@ ensures self.copy().get() == 2\n//@ throws false\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        closed = next(c for c in result["contracts"] if c["target_id"] == self.entry("sample::Counter::is_closed")["id"])
        self.assertEqual(closed["predicates"]["ensures"][0]["left"]["value"]["dependency"], lvalue["id"])
        self.assertEqual(closed["predicates"]["ensures"][1]["left"]["value"]["dependency"], rvalue["id"])

    def test_const_array_footprints_remain_readonly(self):
        self.annotate(self.entry("sample::Counter::is_closed"), "//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies self.values[0]")
        self.assertIn("invalid-predicate", self.errors(lint(self.report)))
        self.rescan()
        self.annotate(self.entry("sample::Counter::enter"), "//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies self.values[0]")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])

    def test_new_include_closure_invalidates_existing_inventory(self):
        source = self.root / "api.cc"
        source.write_text(source.read_text() + '\n#if __has_include("optional.hh")\n#include "optional.hh"\n#endif\n#ifndef OPTIONAL_VALUE\n#define OPTIONAL_VALUE 1\n#endif\nint optional_value() { return OPTIONAL_VALUE; }\n')
        self.rescan()
        self.assertEqual(lint(self.report)["status"], "passed")
        optional = self.root / "optional.hh"
        optional.write_text("#define OPTIONAL_VALUE 2\n")
        result = lint(self.report)
        self.assertIn("stale-inventory", self.errors(result))
        self.assertEqual(len(result["profiles"]), 6)
        self.assertEqual(result["toolchain_fingerprint"], self.report["toolchain"]["lock_fingerprint"])
        optional.unlink()
        self.assertEqual(lint(self.report)["status"], "passed")

    def test_exception_ternaries_and_machine_conditional_literals(self):
        self.annotate(self.entry("sample::Counter::index"), "//@ requires true\n//@ ensures machine(self.closed ? position : 0) >= 0\n//@ ensures machine(self.closed ? 0 : position) >= 0\n//@ throws self.closed ? true : false\n//@ throws sample::Error : exception.code != 0 ? true : false\n//@ modifies nothing")
        result = lint(self.report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        contract = next(c for c in result["contracts"] if c["target_id"] == self.entry("sample::Counter::index")["id"])
        self.assertNotIn("exception_type", contract["predicates"]["throws"][0])
        self.assertIn("exception_type", contract["predicates"]["throws"][1])
        for expression in contract["predicates"]["ensures"]:
            conditional = expression["left"]["value"]
            self.assertEqual(conditional["then"]["type"]["kind"], "integer")
            self.assertEqual(conditional["otherwise"]["type"]["kind"], "integer")

    def test_cli_json_shapes_and_missing_tool_have_stable_errors(self):
        source = self.root / "build/inventory.json"
        source.parent.mkdir()
        output = self.root / "build/lint.json"
        command = [sys.executable, "-m", "cpp_contracts.contracts", "lint", "--inventory", str(source), "--output", str(output)]
        for malformed in ([], None, {"schema_version": 1, "kind": "source-inventory", "profiles": [None]}):
            source.write_text(json.dumps(self.report))
            success = subprocess.run(command, capture_output=True, text=True, timeout=30)
            self.assertEqual(success.returncode, 0, success.stderr)
            source.write_text(json.dumps(malformed))
            failure = subprocess.run(command, capture_output=True, text=True, timeout=30)
            self.assertEqual(failure.returncode, 2, failure.stderr)
            self.assertNotIn("Traceback", failure.stderr)
            self.assertFalse(output.exists())
        source.write_text(json.dumps(self.report))
        missing = subprocess.run([*command, "--libclang", str(self.root / "missing.so")], capture_output=True, text=True, timeout=30)
        self.assertEqual(missing.returncode, 2, missing.stderr)
        report = json.loads(output.read_text())
        self.assertEqual(report["status"], "failed")
        self.assertIn("tool-error", self.errors(report))
        self.assertEqual(len(report["profiles"]), 6)

    def test_cli_never_deletes_source_beneath_an_ancestor_build_directory(self):
        nested = self.root / "build/source-checkout"
        shutil.copytree(Path(__file__).parent / "fixtures/contracts", nested)
        database = nested / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(nested), "file": "api.cc", "arguments": ["clang++", "-I.", "-c", "api.cc"]}]))
        report = inventory(nested, database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        source = nested / "build/inventory.json"
        source.parent.mkdir()
        source.write_text(json.dumps(report))
        config = nested / "api.json"
        config.write_text('{"kind":"source-configuration"}\n')
        link = nested / "build/source-link.json"
        link.symlink_to(nested / "api.hh")
        for target in (nested / "api.hh", config, link):
            before = target.read_bytes()
            failed = subprocess.run([sys.executable, "-m", "cpp_contracts.contracts", "lint", "--inventory", str(source), "--output", str(target)], capture_output=True, text=True, timeout=30)
            self.assertEqual(failed.returncode, 2, failed.stderr)
            self.assertEqual(target.read_bytes(), before)
        self.assertTrue(link.is_symlink())


class MultiProfileSidecarTests(unittest.TestCase):
    """Profile-dependent owners/ownership use disjoint profile-scoped sidecar blocks."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name) / "source"
        self.root.mkdir()
        (self.root / "gate.hh").write_text("""#pragma once
namespace seastar {
#ifdef SEASTAR_GATE_HOLDER_DEBUG
struct ModeLayout {
    int count;
    int debug_tag;
};
struct DebugOnlyRecord {
    int marker;
};
#else
struct ModeLayout {
    int count;
};
#endif

struct GateHolder {
    int count = 0;
    int get_count() const noexcept { return count; }
#ifdef SEASTAR_GATE_HOLDER_DEBUG
    void debug_hold_gate() noexcept { count += 1; }
    int mode_tag() const noexcept { return count + 1; }
#else
    void debug_hold_gate() noexcept { }
    int mode_tag() const noexcept { return count; }
#endif
};

inline int stable_value(int x) noexcept { return x + 1; }
}
""")
        (self.root / "future.hh").write_text("""#pragma once
namespace seastar {
#ifdef SEASTAR_DEBUG_PROMISE
void report_failed_future(int code) noexcept;
#else
inline void report_failed_future(int code) noexcept { (void)code; }
#endif
}
""")
        (self.root / "future.cc").write_text("""#include "future.hh"
#include "gate.hh"
namespace seastar {
#ifdef SEASTAR_DEBUG_PROMISE
void report_failed_future(int code) noexcept { (void)code; }
#endif
int use_gate(GateHolder& holder, ModeLayout& layout) noexcept {
    holder.debug_hold_gate();
    report_failed_future(layout.count);
    return stable_value(holder.get_count());
}
}
""")
        (self.root / "memory_diagnostics.hh").write_text("""#pragma once
namespace seastar {
void dump_memory_diagnostics(int level) noexcept;
}
""")
        (self.root / "memory.cc").write_text("""#include "memory_diagnostics.hh"
namespace seastar {
#ifndef SEASTAR_DEFAULT_ALLOCATOR
void dump_memory_diagnostics(int level) noexcept { (void)level; }
#endif
void trigger_diagnostics(int level) noexcept { dump_memory_diagnostics(level); }
}
""")
        self.dev_db = self.root / "dev_compile_commands.json"
        self.debug_db = self.root / "debug_compile_commands.json"
        self.dev_db.write_text(json.dumps([
            {"directory": str(self.root), "file": name, "arguments": ["clang++", "-I.", "-c", name]}
            for name in ("future.cc", "memory.cc")
        ]))
        self.debug_db.write_text(json.dumps([
            {"directory": str(self.root), "file": name,
             "arguments": ["clang++", "-I.", "-DSEASTAR_GATE_HOLDER_DEBUG",
                           "-DSEASTAR_DEBUG_PROMISE", "-DSEASTAR_DEFAULT_ALLOCATOR", "-c", name]}
            for name in ("future.cc", "memory.cc")
        ]))

    def combined_inventory(self):
        from cpp_contracts.coverage import combine
        dev = inventory(self.root, self.dev_db, ENVIRONMENT / "profiles.json",
                        ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        debug = inventory(self.root, self.debug_db, ENVIRONMENT / "profiles.json",
                          ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-debug"])
        release = inventory(self.root, self.dev_db, ENVIRONMENT / "profiles.json",
                            ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-release"])
        return combine({"c++23-dev": dev, "c++23-debug": debug, "c++23-release": release})

    def _entry_by_name(self, report, profile_id, qualified_name):
        profile = next(p for p in report["profiles"] if p["id"] == profile_id)
        return next(f for f in profile["functions"] if f["qualified_name"] == qualified_name)

    def _blocks_for_id(self, target_id):
        from cpp_contracts.contracts.sidecars import blocks
        found = []
        for path in sorted(self.root.glob("*.contracts.hpp")):
            for block in blocks(path):
                for ann in block["annotations"]:
                    if ann["text"].startswith("bind "):
                        payload = json.loads(ann["text"].removeprefix("bind "))
                        if payload.get("id") == target_id:
                            found.append((path.name, payload, block))
        return found

    def test_same_file_and_cross_file_profile_scoped_blocks_scaffold_and_lint(self):
        report = self.combined_inventory()
        created = scaffold(report)
        self.assertCountEqual(created, [
            "future.cc.contracts.hpp",
            "future.hh.contracts.hpp",
            "gate.hh.contracts.hpp",
            "memory.cc.contracts.hpp",
            "memory_diagnostics.hh.contracts.hpp",
        ])
        for filename in created:
            compiled = subprocess.run(
                ["clang++", "-std=c++23", "-fsyntax-only", "-x", "c++", str(self.root / filename)],
                capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stderr)

        # Profile-invariant function stays a single combined block across all 3 profiles.
        stable_id = self._entry_by_name(report, "c++23-dev", "seastar::stable_value")["id"]
        stable_blocks = self._blocks_for_id(stable_id)
        self.assertEqual(len(stable_blocks), 1)
        self.assertEqual(set(stable_blocks[0][1]["profiles"]), {"c++23-dev", "c++23-debug", "c++23-release"})

        # Same-file profile-dependent owner (gate.hh) produces 2 disjoint blocks in gate.hh.contracts.hpp.
        gate_id = self._entry_by_name(report, "c++23-dev", "seastar::GateHolder::debug_hold_gate")["id"]
        self.assertEqual(gate_id, self._entry_by_name(report, "c++23-debug", "seastar::GateHolder::debug_hold_gate")["id"])
        gate_blocks = self._blocks_for_id(gate_id)
        self.assertEqual(len(gate_blocks), 2)
        self.assertEqual([f for f, _, _ in gate_blocks], ["gate.hh.contracts.hpp", "gate.hh.contracts.hpp"])
        self.assertCountEqual([set(p["profiles"]) for _, p, _ in gate_blocks],
                              [{"c++23-dev", "c++23-release"}, {"c++23-debug"}])

        # Cross-file owner (future.hh vs future.cc) produces 2 disjoint blocks in separate sidecars.
        future_id = self._entry_by_name(report, "c++23-dev", "seastar::report_failed_future")["id"]
        self.assertEqual(future_id, self._entry_by_name(report, "c++23-debug", "seastar::report_failed_future")["id"])
        future_blocks = self._blocks_for_id(future_id)
        self.assertEqual({f: set(p["profiles"]) for f, p, _ in future_blocks}, {
            "future.hh.contracts.hpp": {"c++23-dev", "c++23-release"},
            "future.cc.contracts.hpp": {"c++23-debug"},
        })

        # Cross-file owner + ownership change (memory.cc definition vs memory_diagnostics.hh declaration).
        mem_id = self._entry_by_name(report, "c++23-dev", "seastar::dump_memory_diagnostics")["id"]
        self.assertEqual(mem_id, self._entry_by_name(report, "c++23-debug", "seastar::dump_memory_diagnostics")["id"])
        mem_blocks = self._blocks_for_id(mem_id)
        self.assertEqual({f: (p["ownership"], set(p["profiles"])) for f, p, _ in mem_blocks}, {
            "memory.cc.contracts.hpp": ("definition", {"c++23-dev", "c++23-release"}),
            "memory_diagnostics.hh.contracts.hpp": ("declaration", {"c++23-debug"}),
        })

        result = lint(report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        # Verify each profile gets its own contract with its exact owner & sidecar location.
        future_contracts = {c["profile_id"]: c for c in result["contracts"] if c["target_id"] == future_id}
        self.assertEqual(set(future_contracts), {"c++23-dev", "c++23-debug", "c++23-release"})
        self.assertEqual(future_contracts["c++23-dev"]["source"]["file"], "future.hh")
        self.assertEqual(future_contracts["c++23-dev"]["annotation_source"]["file"], "future.hh.contracts.hpp")
        self.assertEqual(future_contracts["c++23-debug"]["source"]["file"], "future.cc")
        self.assertEqual(future_contracts["c++23-debug"]["annotation_source"]["file"], "future.cc.contracts.hpp")
        self.assertTrue(all(c["proof_status"] == "unproved" for c in result["contracts"]))

    def test_scaffold_preserves_existing_ready_annotations_on_unchanged_sidecars(self):
        dev_only = inventory(self.root, self.dev_db, ENVIRONMENT / "profiles.json",
                             ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        debug_only = inventory(self.root, self.debug_db, ENVIRONMENT / "profiles.json",
                               ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-debug"])
        from cpp_contracts.coverage import combine
        # First scaffold only dev: future.hh.contracts.hpp is created; future.cc.contracts.hpp has use_gate.
        scaffold(dev_only)
        future_hh = self.root / "future.hh.contracts.hpp"
        future_hh.write_text(future_hh.read_text().replace(
            "//@ status pending",
            "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing",
        ))
        before_future_hh = future_hh.read_text()
        # memory_diagnostics.hh.contracts.hpp does not exist in dev_only (definition is in memory.cc).
        self.assertFalse((self.root / "memory_diagnostics.hh.contracts.hpp").exists())

        combined = combine({"c++23-dev": dev_only, "c++23-debug": debug_only})
        created = scaffold(combined)
        self.assertEqual(created, ["memory_diagnostics.hh.contracts.hpp"])
        # Existing ready sidecar is completely preserved!
        self.assertEqual(future_hh.read_text(), before_future_hh)

    def test_profile_scoped_pure_marker_does_not_leak_across_profiles(self):
        report = self.combined_inventory()
        scaffold(report)
        # Mark GateHolder::mode_tag pure ONLY in the debug block (not dev/release).
        mode_id = self._entry_by_name(report, "c++23-dev", "seastar::GateHolder::mode_tag")["id"]
        gate_path = self.root / "gate.hh.contracts.hpp"

        def mark_pure(target_id, required_profile):
            lines = gate_path.read_text().splitlines()
            out = []
            last_bind = None
            for line in lines:
                if line.startswith("//@ bind "):
                    last_bind = json.loads(line.removeprefix("//@ bind "))
                if (line == "//@ status pending" and last_bind
                        and last_bind["id"] == target_id and required_profile in last_bind["profiles"]):
                    out.append(line)
                    out.append("//@ pure")
                    last_bind = None
                    continue
                out.append(line)
            gate_path.write_text("\n".join(out) + "\n")

        mark_pure(mode_id, "c++23-debug")
        result = lint(report)
        self.assertEqual(result["status"], "passed", result["diagnostics"])
        by_profile = {c["profile_id"]: c for c in result["contracts"] if c["target_id"] == mode_id}
        self.assertTrue(by_profile["c++23-debug"]["pure"])
        self.assertFalse(by_profile["c++23-dev"]["pure"])
        self.assertFalse(by_profile["c++23-release"]["pure"])

        # Calling the debug-only pure method from the shared combined use_gate block
        # must fail closed on c++23-dev/c++23-release rather than leaking purity.
        use_gate_id = self._entry_by_name(report, "c++23-dev", "seastar::use_gate")["id"]
        future_cc = self.root / "future.cc.contracts.hpp"
        future_lines = future_cc.read_text().splitlines()
        updated = []
        last_bind = None
        for line in future_lines:
            if line.startswith("//@ bind "):
                last_bind = json.loads(line.removeprefix("//@ bind "))
            if line == "//@ status pending" and last_bind and last_bind["id"] == use_gate_id:
                updated.extend([
                    "//@ status ready",
                    "//@ requires true",
                    "//@ ensures holder.mode_tag() >= 0",
                    "//@ throws false",
                    "//@ modifies nothing",
                ])
                last_bind = None
                continue
            updated.append(line)
        future_cc.write_text("\n".join(updated) + "\n")
        leaked = lint(report)
        self.assertEqual(leaked["status"], "failed")
        self.assertTrue(any(d["code"] == "invalid-predicate" and d["target_id"] == use_gate_id
                            for d in leaked["diagnostics"]))

        # Once dev/release also explicitly mark mode_tag pure, all 3 profiles pass.
        mark_pure(mode_id, "c++23-dev")
        passed = lint(report)
        self.assertEqual(passed["status"], "passed", passed["diagnostics"])

    def test_member_models_use_first_type_block_for_each_profile(self):
        report = self.combined_inventory()
        scaffold(report)
        path = self.root / "gate.hh.contracts.hpp"
        lines = path.read_text().splitlines()
        index = next(i for i, line in enumerate(lines) if line.startswith("//@ type ")
                     and json.loads(line.removeprefix("//@ type "))["cpp"] == "seastar::GateHolder")
        holder = json.loads(lines[index].removeprefix("//@ type "))
        declaration = lines[index + 1]

        def scoped(profile, model):
            return ["//@ type " + json.dumps({**holder, "profiles": [profile]}),
                    f"//@ model {model}(self) -> bool = true", declaration]

        # Leave release without a type block. The duplicate must not replace debug's model.
        lines[index:index + 2] = (scoped("c++23-debug", "debug_model") + scoped("c++23-dev", "dev_model")
                                  + scoped("c++23-debug", "replacement"))
        path.write_text("\n".join(lines) + "\n")
        result = lint(report)
        self.assertEqual([(d["code"], d["message"]) for d in result["diagnostics"]],
                         [("invalid-predicate", "duplicate canonical type contract")])
        self.assertEqual([(t["profile_id"], list(t["models"])) for t in result["types"] if t["type_id"] == holder["id"]],
                         [("c++23-debug", ["debug_model"]), ("c++23-dev", ["dev_model"])])
        getter = self._entry_by_name(report, "c++23-dev", "seastar::GateHolder::get_count")
        self.assertEqual({c["profile_id"]: list(c["models"]) for c in result["contracts"] if c["target_id"] == getter["id"]},
                         {"c++23-dev": ["dev_model"], "c++23-debug": ["debug_model"], "c++23-release": []})

    def test_profile_scoped_type_blocks_positive_and_negative_controls(self):
        report = self.combined_inventory()
        scaffold(report)
        gate_path = self.root / "gate.hh.contracts.hpp"
        original = gate_path.read_text()

        # Verify scaffold emitted disjoint profile-scoped //@ type blocks for ModeLayout.
        type_payloads = [
            json.loads(line.removeprefix("//@ type "))
            for line in original.splitlines() if line.startswith("//@ type ")
        ]
        mode_types = [p for p in type_payloads if p["cpp"] == "seastar::ModeLayout"]
        self.assertEqual(len(mode_types), 2)
        self.assertCountEqual([set(p["profiles"]) for p in mode_types],
                              [{"c++23-debug"}, {"c++23-dev", "c++23-release"}])
        debug_only = next(p for p in type_payloads if p["cpp"] == "seastar::DebugOnlyRecord")
        self.assertNotIn("profiles", debug_only)

        # Positive (d): debug-only field invariant on debug ModeLayout block passes.
        lines = original.splitlines()
        for idx, line in enumerate(lines):
            if line.startswith("//@ type "):
                payload = json.loads(line.removeprefix("//@ type "))
                if payload["cpp"] == "seastar::ModeLayout" and payload.get("profiles") == ["c++23-debug"]:
                    lines[idx] = line + "\n//@ invariant self.debug_tag >= 0"
        gate_path.write_text("\n".join(lines) + "\n")
        passed = lint(report)
        self.assertEqual(passed["status"], "passed", passed["diagnostics"])
        debug_type = next(t for t in passed["types"]
                          if t["profile_id"] == "c++23-debug" and t["predicates"]["invariant"])
        self.assertEqual(debug_type["proof_status"], "unproved")

        # Negative (d): debug-only field invariant on dev/release ModeLayout block fails closed.
        lines = original.splitlines()
        for idx, line in enumerate(lines):
            if line.startswith("//@ type "):
                payload = json.loads(line.removeprefix("//@ type "))
                if payload["cpp"] == "seastar::ModeLayout" and "c++23-dev" in payload.get("profiles", []):
                    lines[idx] = line + "\n//@ invariant self.debug_tag >= 0"
        gate_path.write_text("\n".join(lines) + "\n")
        self.assertIn("invalid-predicate", {d["code"] for d in lint(report)["diagnostics"]})

        # Negative (a): duplicate/overlapping //@ type blocks on the same (profile_id, type_id).
        debug_mode = next(p for p in mode_types if p["profiles"] == ["c++23-debug"])
        duplicate_type = (
            "//@ type " + json.dumps(debug_mode, sort_keys=True)
            + "\nstruct record_" + debug_mode["id"][:20] + ";"
        )
        gate_path.write_text(original.replace("\n}\n", "\n\n" + duplicate_type + "\n}\n"))
        dup_result = lint(report)
        self.assertEqual(dup_result["status"], "failed")
        self.assertTrue(any(d["code"] == "invalid-predicate" and "duplicate canonical type contract" in d["message"]
                            for d in dup_result["diagnostics"]))

        # Negative (b): unscoped //@ type when record locations differ across profiles.
        lines = original.splitlines()
        for idx, line in enumerate(lines):
            if line.startswith("//@ type "):
                payload = json.loads(line.removeprefix("//@ type "))
                if payload["cpp"] == "seastar::ModeLayout" and payload.get("profiles") == ["c++23-debug"]:
                    unscoped = {k: v for k, v in payload.items() if k != "profiles"}
                    lines[idx] = "//@ type " + json.dumps(unscoped, sort_keys=True)
        gate_path.write_text("\n".join(lines) + "\n")
        unscoped_result = lint(report)
        self.assertEqual(unscoped_result["status"], "failed")
        self.assertTrue(any(d["code"] == "invalid-predicate" and "stale or misplaced defining-type annotation" in d["message"]
                            for d in unscoped_result["diagnostics"]))

        # Negative (c): //@ type "profiles" referencing unexamined profile, duplicate profile,
        # or a profile where the record is absent (DebugOnlyRecord in c++23-dev).
        for case, target_cpp, bad_profiles in (
            ("unexamined", "seastar::ModeLayout", ["c++23-debug", "c++26-dev"]),
            ("duplicate-profile", "seastar::ModeLayout", ["c++23-debug", "c++23-debug"]),
            ("absent-record", "seastar::DebugOnlyRecord", ["c++23-debug", "c++23-dev"]),
        ):
            with self.subTest(case=case):
                lines = original.splitlines()
                for idx, line in enumerate(lines):
                    if line.startswith("//@ type "):
                        payload = json.loads(line.removeprefix("//@ type "))
                        if payload["cpp"] == target_cpp and (
                            target_cpp == "seastar::DebugOnlyRecord" or payload.get("profiles") == ["c++23-debug"]
                        ):
                            mutated = {**payload, "profiles": bad_profiles}
                            lines[idx] = "//@ type " + json.dumps(mutated, sort_keys=True)
                gate_path.write_text("\n".join(lines) + "\n")
                bad = lint(report)
                self.assertEqual(bad["status"], "failed")
                self.assertTrue(any(d["code"] == "invalid-predicate" for d in bad["diagnostics"]))

    def test_negative_controls_fail_closed_for_disjoint_profile_bindings(self):
        report = self.combined_inventory()
        scaffold(report)
        self.assertEqual(lint(report)["status"], "passed")
        snapshot_files = {p: p.read_text() for p in self.root.glob("*.contracts.hpp")}

        def restore():
            for p, content in snapshot_files.items():
                p.write_text(content)

        # 1. Overlapping profiles between two blocks for the same canonical ID -> duplicate.
        gate_id = self._entry_by_name(report, "c++23-dev", "seastar::GateHolder::debug_hold_gate")["id"]
        gate_path = self.root / "gate.hh.contracts.hpp"
        gate_text = gate_path.read_text()
        _, dev_payload, dev_block = next(
            item for item in self._blocks_for_id(gate_id) if "c++23-dev" in item[1]["profiles"]
        )
        overlap_payload = {**dev_payload, "profiles": {"c++23-dev": dev_payload["profiles"]["c++23-dev"]}}
        duplicate_block = "\n".join([
            "//@ target " + next(a["text"].removeprefix("target ") for a in dev_block["annotations"] if a["text"].startswith("target ")),
            "//@ bind " + json.dumps(overlap_payload, sort_keys=True),
            "//@ status pending",
            dev_block["declaration"],
        ])
        gate_path.write_text(gate_text.replace("\n}\n", "\n\n" + duplicate_block + "\n}\n"))
        result = lint(report)
        self.assertEqual(result["status"], "failed")
        self.assertIn("duplicate", {d["code"] for d in result["diagnostics"]})
        restore()

        # 2. Missing one profile from the partition for an ID -> missing.
        future_cc = self.root / "future.cc.contracts.hpp"
        future_id = self._entry_by_name(report, "c++23-debug", "seastar::report_failed_future")["id"]
        future_cc_blocks = future_cc.read_text().split("\n\n")
        future_cc.write_text("\n\n".join(b for b in future_cc_blocks if future_id not in b))
        result = lint(report)
        self.assertEqual(result["status"], "failed")
        missing = [d for d in result["diagnostics"] if d["code"] == "missing" and d["target_id"] == future_id]
        self.assertEqual(len(missing), 1)
        self.assertEqual(missing[0]["source"]["file"], "future.cc")
        self.assertIn("c++23-debug", missing[0]["message"])
        restore()

        # 3. Stale source_fingerprint in ONLY ONE profile while other profile is fresh -> stale + missing.
        mem_diag = self.root / "memory_diagnostics.hh.contracts.hpp"
        mem_id = self._entry_by_name(report, "c++23-debug", "seastar::dump_memory_diagnostics")["id"]
        lines = mem_diag.read_text().splitlines()
        for idx, line in enumerate(lines):
            if line.startswith("//@ bind ") and mem_id in line:
                payload = json.loads(line.removeprefix("//@ bind "))
                payload["profiles"]["c++23-debug"]["source_fingerprint"] = "0" * 64
                lines[idx] = "//@ bind " + json.dumps(payload, sort_keys=True)
        mem_diag.write_text("\n".join(lines) + "\n")
        result = lint(report)
        self.assertEqual(result["status"], "failed")
        codes = {d["code"] for d in result["diagnostics"]}
        self.assertTrue({"stale", "missing"} <= codes)
        restore()

        # 4. Block placed in the wrong sidecar file for its profile's owner["file"] -> stale + missing.
        _, debug_payload, debug_block = next(
            item for item in self._blocks_for_id(future_id) if "c++23-debug" in item[1]["profiles"]
        )
        debug_text = "\n".join([
            "//@ target " + next(a["text"].removeprefix("target ") for a in debug_block["annotations"] if a["text"].startswith("target ")),
            "//@ bind " + json.dumps(debug_payload, sort_keys=True),
            "//@ status pending",
            debug_block["declaration"],
        ])
        future_cc_blocks = future_cc.read_text().split("\n\n")
        future_cc.write_text("\n\n".join(b for b in future_cc_blocks if future_id not in b))
        future_hh = self.root / "future.hh.contracts.hpp"
        future_hh.write_text(future_hh.read_text().replace("\n}\n", "\n\n" + debug_text + "\n}\n"))
        result = lint(report)
        self.assertEqual(result["status"], "failed")
        self.assertTrue(any(d["code"] == "stale" and "adjacent" in d["message"] for d in result["diagnostics"]))
        self.assertIn("missing", {d["code"] for d in result["diagnostics"]})
        restore()

        # 5. Combining two profiles with different bindings into a single block -> stale.
        lines = future_hh.read_text().splitlines()
        for idx, line in enumerate(lines):
            if line.startswith("//@ bind ") and future_id in line:
                payload = json.loads(line.removeprefix("//@ bind "))
                payload["profiles"]["c++23-debug"] = debug_payload["profiles"]["c++23-debug"]
                lines[idx] = "//@ bind " + json.dumps(payload, sort_keys=True)
        future_hh.write_text("\n".join(lines) + "\n")
        result = lint(report)
        self.assertEqual(result["status"], "failed")
        self.assertIn("stale", {d["code"] for d in result["diagnostics"]})
        restore()

        # 6. Extra/unobserved profile listed in payload["profiles"] -> stale.
        lines = future_hh.read_text().splitlines()
        for idx, line in enumerate(lines):
            if line.startswith("//@ bind ") and future_id in line:
                payload = json.loads(line.removeprefix("//@ bind "))
                payload["profiles"]["c++26-dev"] = payload["profiles"]["c++23-dev"]
                lines[idx] = "//@ bind " + json.dumps(payload, sort_keys=True)
        future_hh.write_text("\n".join(lines) + "\n")
        result = lint(report)
        self.assertEqual(result["status"], "failed")
        self.assertIn("stale", {d["code"] for d in result["diagnostics"]})


if __name__ == "__main__":
    unittest.main()
