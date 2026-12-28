"""Real Clang integration and differential checks against the original C++ bodies."""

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

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.inventory import extract as inventory_extract, inventory, native_roles
from cpp_contracts.verification import check
from cpp_contracts.ir import extract_ir, IRError, validate, current_implementation, validate_node_descriptors
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.execute import execute
from cpp_contracts.ir.identity import implementation_identity
from cpp_contracts.ir.extract import Lowerer, _link
from cpp_contracts.ir.schema import NODE_FIELDS, walk_nodes, SCHEMA_VERSION


FIXTURES = Path(__file__).parent / "fixtures" / "ir"
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


def run(*arguments, **options):
    options.setdefault("timeout", 60)
    return subprocess.run(arguments, text=True, capture_output=True, check=True, **options)


def prepare(root):
    shutil.copytree(FIXTURES, root, dirs_exist_ok=True)
    (root / ".gitignore").write_text("_build/\n")
    (root / "compile_commands.json").write_text(json.dumps([
        {"directory": str(root), "file": "src/cases.cc", "arguments": ["clang++", "-c", "src/cases.cc"]}]))


def extract(root, **options):
    return extract_ir(root, root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                      ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"], **options)


class LinkTests(unittest.TestCase):
    @staticmethod
    def function(name, *targets, external=(), assumptions=(), status="extracted"):
        return {"id": name, "extraction_status": status, "assumptions": list(assumptions),
                "body": [{"op": "call", "target": target} for target in targets] if status == "extracted" else None,
                "source_references": [{"id": target, "external": target in external} for target in targets]}

    def test_recursive_callers_propagate_status_and_assumptions_independently(self):
        for reverse in (False, True):
            with self.subTest(reverse=reverse):
                entry = self.function("entry", "left", "right", "left")
                left = self.function("left", "right", "missing", external=("missing",))
                right = self.function("right", "left", "bad", "support", external=("support",))
                bad = self.function("bad", status="unsupported")
                support = self.function("support", assumptions=("standard-scalar-allocation-v1",))
                functions = [entry, left, right, bad, support]
                _link(functions[::-1] if reverse else functions)

                for caller in (entry, left, right):
                    self.assertEqual(caller["closure_status"], "unsupported")
                    self.assertEqual(caller["proof_status"], "unsupported")
                    self.assertEqual(caller["assumptions"], ["standard-scalar-allocation-v1"])
                    self.assertIsNot(caller["assumptions"], support["assumptions"])
                self.assertEqual(bad["assumptions"], [])
                self.assertEqual(support["proof_status"], "unproved")
                self.assertEqual([(d["target"], d["status"]) for d in entry["dependencies"]],
                                 [("left", "unsupported"), ("right", "unsupported")])
                self.assertEqual(left["dependencies"][0], {"target": "missing", "kind": "external",
                                                           "status": "assumption-required", "used_as_axiom": False})
                self.assertEqual(right["dependencies"][-1], {"target": "support", "kind": "external",
                                                             "status": "unproved", "used_as_axiom": False})

    def test_assumption_only_cycle_preserves_unproved_status_and_sorted_union(self):
        first = self.function("first", "second", assumptions=("z",))
        second = self.function("second", "first", "second", assumptions=("a",))
        isolated = self.function("isolated", assumptions=("y", "b", "y"))
        _link([first, second, isolated])
        for function in (first, second, isolated):
            self.assertEqual(function["closure_status"], "extracted")
            self.assertEqual(function["proof_status"], "unproved")
        self.assertEqual(first["assumptions"], ["a", "z"])
        self.assertEqual(second["assumptions"], ["a", "z"])
        self.assertEqual(isolated["assumptions"], ["b", "y"])

    def test_missing_internal_target_seeds_incomplete_closure(self):
        caller = self.function("caller", "callee")
        callee = self.function("callee", "missing")
        _link([caller, callee])
        self.assertEqual(callee["dependencies"][0]["status"], "missing")
        self.assertEqual(caller["dependencies"][0]["status"], "incomplete")
        self.assertEqual(caller["proof_status"], "incomplete")


class SourceCaptureTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.header = self.root / "value.hh"
        self.header.write_text("#define VALUE 1u\n")
        (self.root / "entry.cc").write_text('#include "value.hh"\nunsigned entry() { return VALUE; }\n')
        self.database = self.root / "compile_commands.json"
        self.commands = [{"file": "entry.cc", "directory": str(self.root), "arguments": ["clang++", "-c", "entry.cc"]}]
        self.database.write_text(json.dumps(self.commands))
        self.inputs = (self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        self.options = {"selected_profiles": ["c++23-dev"]}

    def test_capture_shares_only_one_inventory_and_reparses_for_lint_and_ir(self):
        manifest = json.loads(self.inputs[2].read_text())
        manifest.update(dialects=["c++23"], modes={"dev": ["-O2"]}, preserve_compilation_flags=True)
        profiles = self.root / "profiles.json"
        profiles.write_text(json.dumps(manifest))
        self.inputs = (*self.inputs[:2], profiles, self.inputs[3])
        self.commands[0]["arguments"] = [shutil.which("clang++"), "-DKEEP_ME", "--target=" + manifest["target"],
                                          "-march=" + manifest["cpu"], "-O2", "-std=c++23", "-c", "entry.cc"]
        self.database.write_text(json.dumps(self.commands))
        original = inventory(*self.inputs, **self.options)
        scaffold(original)
        expected = extract_ir(*self.inputs, **self.options)
        with patch.object(inventory_extract, "_extract", wraps=inventory_extract._extract) as declarations, \
                patch.object(native_roles, "_capture_query", wraps=native_roles._capture_query) as queries:
            for capture in (1, 2):
                ir, contracts, joined = check.source_inputs(*self.inputs, **self.options)
                self.assertEqual(declarations.call_count, capture)
                self.assertEqual(queries.call_count, 3 * capture)
                self.assertEqual(ir, expected)
                function, = ir["profiles"][0]["functions"]
                contract, = contracts["contracts"]
                self.assertIs(joined[("c++23-dev", function["id"])], contract)
                self.assertIsNot(function["owner"], contract["source"])
        for public in (inventory, extract_ir, check.source_inputs):
            with self.subTest(public=public), self.assertRaises(TypeError):
                public(*self.inputs, **self.options, linted=original)

    def test_capture_rejects_changes_during_lint(self):
        scaffold(inventory(*self.inputs, **self.options))
        lock = self.root / "lock.json"
        lock.write_bytes(self.inputs[3].read_bytes())
        inputs = (*self.inputs[:3], lock)
        changed = {**self.commands[0], "arguments": ["clang++", "-DCHANGED", "-c", "entry.cc"]}
        for path, value, reason in (
            (self.header, "#define VALUE 2u\n", "source/build inputs changed"),
            (self.database, json.dumps([changed]), "compilation commands changed"),
            (self.database, json.dumps(self.commands * 2), "compilation commands changed"),
            (lock, json.dumps({**json.loads(lock.read_text()), "extra": True}), "toolchain changed"),
        ):
            def mutate(*args, **kwargs):
                contracts = lint(*args, **kwargs)
                path.write_text(value)
                return contracts

            before = path.read_bytes()
            try:
                with self.subTest(path=path), patch.object(check, "lint", mutate), \
                        self.assertRaisesRegex(check.VerificationError, reason):
                    check.source_inputs(*inputs, **self.options)
            finally:
                path.write_bytes(before)

    def test_capture_rejects_changed_native_receipt_on_ir_reparse(self):
        scaffold(inventory(*self.inputs, **self.options))
        capture = native_roles.capture

        def changed(clang, tu, source):
            facts = capture(clang, tu, source)
            if isinstance(clang, IRClang):
                tu.native_role_receipt["facts_fingerprint"] = "changed"
            return facts

        with patch.object(native_roles, "capture", changed), \
                self.assertRaisesRegex(check.VerificationError, "native source-role evidence changed"):
            check.source_inputs(*self.inputs, **self.options)

    def test_mode_rejected_before_ir_reparse_still_runs_second_inventory(self):
        self.commands[0]["arguments"].insert(1, "-fwrapv")
        self.database.write_text(json.dumps(self.commands))
        scaffold(inventory(*self.inputs, **self.options))
        with patch.object(inventory_extract, "_extract", wraps=inventory_extract._extract) as declarations:
            ir, _, _ = check.source_inputs(*self.inputs, **self.options)
        self.assertEqual(declarations.call_count, 2)
        self.assertEqual(ir["profiles"][0]["status"], "unsupported")
        self.assertEqual(ir["profiles"][0]["functions"], [])


class IRTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temporary.cleanup)
        cls.root = Path(cls.temporary.name)
        prepare(cls.root)
        run("git", "init", "-q", str(cls.root))
        run("git", "-C", str(cls.root), "add", ".")
        run("git", "-C", str(cls.root), "-c", "user.name=IR fixture", "-c", "user.email=ir@example.invalid",
            "commit", "-qm", "Record actual C++ fixtures")
        cls.revision = run("git", "-C", str(cls.root), "rev-parse", "HEAD").stdout.strip()
        cls.report = extract(cls.root)
        cls.native = {}
        cls.build = cls.root / "_build"
        cls.build.mkdir()
        definitions = json.loads((ENVIRONMENT / "profiles.json").read_text())
        for profile in cls.report["profiles"]:
            dialect, mode = profile["id"].rsplit("-", 1)
            output = cls.build / profile["id"]
            run(os.environ.get("CLANGXX", "clang++"), "-std=" + dialect, "--target=" + definitions["target"],
                "-march=" + definitions["cpu"], *definitions["modes"][mode], str(cls.root / "src/cases.cc"),
                str(cls.root / "driver.cc"), "-o", str(output))
            cls.native[profile["id"]] = output
        cls.sanitized = cls.build / "sanitized"
        run(os.environ.get("CLANGXX", "clang++"), "-std=c++23", "-O1", "-g", "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", str(cls.root / "src/cases.cc"),
            str(cls.root / "driver.cc"), "-o", str(cls.sanitized))

    def functions(self, profile=None):
        selected = profile or self.report["profiles"][0]
        return {function["qualified_name"].removeprefix("specimen::"): function for function in selected["functions"]}

    def trace(self, name, arguments=(), *, profile=None, **options):
        selected = profile or self.report["profiles"][0]
        return execute(self.report, selected["id"], self.functions(selected)[name]["id"], list(arguments), **options)

    def test_operator_and_evaluation_checks_are_specific_to_the_operation(self):
        for name, op, field, invalid, message in (
            ("conditional", "unary", "operator", "*", "invalid IR operator"),
            ("plus_one", "binary", "operator", [], "invalid IR operator"),
            ("branch_loop", "assign", "operator", "+", "invalid IR operator"),
            ("plus_one", "binary", "evaluation", "pure-arguments", "invalid evaluation order"),
            ("branch_loop", "assign", "evaluation", "pure-operands", "invalid evaluation order"),
            ("internal_call", "call", "evaluation", "right-before-left", "invalid evaluation order"),
        ):
            with self.subTest(op=op, field=field):
                function = copy.deepcopy(self.functions()[name])
                profile = {**self.report["profiles"][0], "functions": [function]}
                node = next(node for node in walk_nodes(function["body"]) if node["op"] == op)
                node[field] = invalid
                with self.assertRaisesRegex(IRError, message):
                    validate({**self.report, "profiles": [profile]})

    def test_extension_child_keeps_scalar_checks_in_order_on_revalidation(self):
        function = copy.deepcopy(self.functions()["plus_one"])
        profile = {**self.report["profiles"][0], "functions": [function]}
        report = {**self.report, "profiles": [profile]}
        binary = function["body"]["statements"][0]["value"]
        function["body"] = {"id": "wrapper", "op": "wrapper", "child": binary,
                            "source": binary["source"], "type": {"kind": "void"}}
        fields = {**NODE_FIELDS, "wrapper": {"child"}}
        validate(report, node_fields=fields)
        with self.assertRaisesRegex(IRError, "invalid fields for IR node wrapper"):
            validate(report)

        binary.update(operator="=", evaluation="pure-arguments")
        binary["right"]["id"] = binary["left"]["id"]
        with self.assertRaisesRegex(IRError, "invalid IR operator"):
            validate(report, node_fields=fields)
        binary["operator"] = "+"
        with self.assertRaisesRegex(IRError, "invalid evaluation order"):
            validate(report, node_fields=fields)
        binary["evaluation"] = "pure-operands"
        with self.assertRaisesRegex(IRError, "invalid or duplicate node identity"):
            validate(report, node_fields=fields)
        binary["right"] = binary["left"]["place"]
        with self.assertRaisesRegex(IRError, "invalid operation for IR expression"):
            validate(report, node_fields=fields)

    def test_source_revision_profiles_and_inventory_identities(self):
        self.assertEqual(self.report["source_revision"], self.revision)
        self.assertFalse(self.report["source_dirty"])
        self.assertEqual(len(self.report["profiles"]), 6)
        original = inventory(self.root, self.root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                             ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"])
        for profile, source in zip(self.report["profiles"], original["profiles"]):
            self.assertEqual(profile["status"], "extracted", profile)
            self.assertEqual({function["id"] for function in profile["functions"]}, {function["id"] for function in source["functions"]})
            for function in profile["functions"]:
                self.assertNotEqual(function["proof_status"], "proved")
                self.assertFalse(any(dep["used_as_axiom"] for dep in function["dependencies"]))
                for node in walk_nodes(function["body"]):
                    self.assertEqual(node["source"]["begin"]["file"], "src/cases.cc")
                    self.assertGreater(node["source"]["begin"]["line"], 0)

    def test_compiled_differential_normal_and_exceptional_outcomes_all_profiles(self):
        samples = {
            "branch_loop": [[-3], [0], [1], [5], [10]], "wrap": [[0], [4294967295]],
            "wide": [[0], [18446744073709551615]], "narrow": [[127], [128], [255], [256]],
            "quotient": [[-7, 3], [7, -3], [-7, -3]], "remainder": [[-7, 3], [7, -3]],
            "shift": [[1, 3], [-1, 1], [1, 31]], "arithmetic_right": [[-7, 1], [7, 1]],
            "logical": [[0, 0], [1, 2]], "conditional": [[0, 7], [1, 7]],
            "discarded_comma": [[]], "discarded_statement": [[]], "discarded_conditional": [[0], [1]],
            "discarded_nested": [[]], "discarded_effects": [[]], "discarded_deref": [[]],
            "internal_call": [[9]], "recursive": [[7]], "throw_negative": [[-4], [4]],
            "catch_negative": [[-5], [5]], "catch_all": [[-5], [5]],
            "heap_roundtrip": [[0], [9], [-2]], "heap_zero": [[]], "heap_throw_initializer": [[3], [-3]],
            "macro_add": [[4]], "macro_parameters": [[5, 2], [2, 5]], "macro_locals": [[]], "macro_shadow": [[]],
            "null_argument": [[None]],
            "pointer_unary_plus": [[]], "null_pointer_unary_plus": [[]], "before_lifetime_comparison": [[]],
        }
        for profile in self.report["profiles"]:
            for name, arguments_list in samples.items():
                for arguments in arguments_list:
                    with self.subTest(profile=profile["id"], function=name, arguments=arguments):
                        trace = self.trace(name, arguments, profile=profile)
                        outcome = trace["outcome"]
                        self.assertIn(outcome["kind"], {"normal", "exception"}, trace)
                        expected = outcome["kind"] + ":" + ("int:" if outcome["kind"] == "exception" else "") + str(outcome["value"])
                        padded = arguments + [0] * (2 - len(arguments))
                        native = run(str(self.native[profile["id"]]), name, *(str(value) if value is not None else "0" for value in padded)).stdout
                        self.assertEqual(native, expected)
                        self.assertEqual(trace["proof_status"], "unproved")

    def test_discarded_lvalues_preserve_effects_without_reading_values(self):
        for profile in self.report["profiles"]:
            for name, arguments, expected in (("discarded_comma", [], 7), ("discarded_statement", [], 9),
                                              ("discarded_conditional", [0], 11), ("discarded_conditional", [1], 11),
                                              ("discarded_nested", [], 13), ("discarded_effects", [], 4),
                                              ("discarded_deref", [], 17)):
                with self.subTest(profile=profile["id"], function=name, arguments=arguments):
                    trace = self.trace(name, arguments, profile=profile)
                    self.assertEqual(trace["outcome"], {"kind": "normal", "value": expected})
                    self.assertFalse(any(not obj["initialized"] and event["event"] == "load"
                                         and event.get("object") == identity
                                         for identity, obj in trace["heap"].items() for event in trace["trace"]))

    def test_macro_declarations_have_distinct_objects_and_cleanup(self):
        for profile in self.report["profiles"]:
            for name in ("macro_parameters", "macro_locals", "macro_shadow"):
                with self.subTest(profile=profile["id"], function=name):
                    function = self.functions(profile)[name]
                    declarations = function["parameters"] + [node["variable"] for node in walk_nodes(function["body"])
                                                             if node["op"] == "declare"]
                    self.assertEqual(len(declarations), len({variable["id"] for variable in declarations}))
                    trace = self.trace(name, [5, 2] if name == "macro_parameters" else [], profile=profile)
                    self.assertEqual(trace["outcome"]["kind"], "normal")
                    self.assertFalse(any(obj["storage_alive"] for obj in trace["heap"].values()))

    def test_null_entry_domain_is_enforced(self):
        for profile in self.report["profiles"]:
            self.assertEqual(self.trace("null_argument", [None], profile=profile)["outcome"], {"kind": "normal", "value": 1})
            for value in (0, 1, False, "null", {}):
                with self.subTest(profile=profile["id"], value=value), self.assertRaisesRegex(IRError, "nullptr domain"):
                    self.trace("null_argument", [value], profile=profile)

    def test_damaged_serialized_descriptors_fail_before_execution(self):
        cases = [("heap_roundtrip", "allocate", "allocated_type", None),
                 ("throw_negative", "throw", "exception_type", []),
                 ("catch_negative", "catch", "exception_type", []),
                 ("internal_call", "call", "target", {}),
                 ("plus_one", "binary", "domain", {"arithmetic": "machine", "type": [], "overflow": "undefined"}),
                 ("internal_call", "call", "outcomes", {}),
                 ("heap_roundtrip", "allocate", "allocation_kind", []),
                 ("plus_one", "binary", "evaluation", []),
                 ("throw_negative", "throw", "lifetime", []),
                 ("branch_loop", "scope", "cleanup", [])]
        for name, op, field, bad in cases:
            with self.subTest(function=name, field=field):
                damaged = json.loads(json.dumps(self.report))
                function = next(function for function in damaged["profiles"][0]["functions"]
                                if function["id"] == self.functions()[name]["id"])
                node = next(node for node in walk_nodes(function["body"]) if node["op"] == op)
                node[field] = bad
                with self.assertRaises(IRError):
                    validate(damaged)
                with self.assertRaises(IRError):
                    execute(damaged, damaged["profiles"][0]["id"], function["id"], [1] * len(function["parameters"]))
        for name in ("macro_parameters", "macro_locals"):
            damaged = copy.deepcopy(self.report)
            function = next(function for function in damaged["profiles"][0]["functions"] if function["id"] == self.functions()[name]["id"])
            variables = function["parameters"] or [node["variable"] for node in walk_nodes(function["body"]) if node["op"] == "declare"]
            variables[1]["id"] = variables[0]["id"]
            with self.assertRaisesRegex(IRError, "duplicate variable declaration"):
                validate(damaged)

    def test_explicit_machine_domains_and_overflow_guards(self):
        functions = self.functions()
        signed = next(node for node in walk_nodes(functions["plus_one"]["body"]) if node["op"] == "binary")
        unsigned = next(node for node in walk_nodes(functions["wrap"]["body"]) if node["op"] == "binary")
        self.assertEqual(signed["domain"]["arithmetic"], "machine")
        self.assertEqual(signed["domain"]["overflow"], "undefined")
        self.assertIn("signed-result-representable", signed["requires"])
        self.assertEqual(unsigned["domain"]["overflow"], "modulo-2^bits")
        self.assertEqual(unsigned["type"]["bits"], 32)
        self.assertTrue(any(obligation["kind"] == "defined-behavior" and obligation["status"] == "unproved"
                            for obligation in functions["plus_one"]["obligations"]))

    def test_undefined_fixtures_rejected_by_ir_and_native_sanitizers(self):
        cases = [("plus_one", [2147483647], "signed integer overflow"),
                 ("quotient", [1, 0], "division by zero"),
                 ("quotient", [-2147483648, -1], "cannot be represented"),
                 ("shift", [1, 32], "shift exponent"),
                 ("heap_use_after_delete", [3], "heap-use-after-free"),
                 ("double_delete", [3], "double-free")]
        for name, arguments, diagnostic in cases:
            with self.subTest(function=name):
                trace = self.trace(name, arguments)
                self.assertEqual(trace["outcome"]["kind"], "undefined", trace)
                self.assertEqual(trace["outcome"]["source"]["begin"]["file"], "src/cases.cc")
                padded = arguments + [0] * (2 - len(arguments))
                result = subprocess.run([str(self.sanitized), name, *map(str, padded)], capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(diagnostic, result.stderr)

    def test_lifetime_cleanup_exception_initialization_and_allocation_failure(self):
        trace = self.trace("catch_negative", [-4])
        self.assertEqual(trace["outcome"], {"kind": "normal", "value": -4})
        self.assertFalse(any(obj["alive"] for obj in trace["heap"].values()))
        events = [event["event"] for event in trace["trace"]]
        throw = events.index("throw")
        catch = events.index("catch")
        self.assertIn("end-lifetime", events[throw:catch])
        for name in ("scope_escape", "heap_indeterminate"):
            self.assertEqual(self.trace(name)["outcome"]["kind"], "undefined")
        thrown = self.trace("heap_throw_initializer", [-3])
        allocations = {key: value for key, value in thrown["heap"].items() if value["storage"] == "scalar-new"}
        self.assertEqual(len(allocations), 1)
        self.assertFalse(next(iter(allocations.values()))["alive"])
        allocation_id = next(iter(allocations))
        self.assertFalse(any(event["event"] == "begin-lifetime" and event.get("object") == allocation_id for event in thrown["trace"]))
        self.assertTrue(any(event["event"] == "deallocate" and event.get("object") == allocation_id for event in thrown["trace"]))
        failure = self.trace("heap_roundtrip", [3], allocation_failure_at=1)
        self.assertEqual(failure["outcome"]["kind"], "exception")
        self.assertEqual(failure["outcome"]["exception_type"]["cpp"], "std::bad_alloc")
        self.assertFalse(any(obj["storage"] == "scalar-new" for obj in failure["heap"].values()))
        self.assertIn("standard-scalar-allocation-v1", self.report["external_assumptions"])

    def test_noexcept_and_progress_are_distinct_outcomes(self):
        for profile in self.report["profiles"]:
            with self.subTest(profile=profile["id"]):
                self.assertEqual(self.trace("noexcept_escape", [-1], profile=profile)["outcome"]["kind"], "terminate")
                native = subprocess.run([str(self.native[profile["id"]]), "noexcept_escape", "-1", "0"], capture_output=True, text=True, timeout=30)
                self.assertNotEqual(native.returncode, 0)
                self.assertIn("terminate", native.stderr)
        bounded = self.trace("recursive", [10000], step_limit=80)
        self.assertEqual(bounded["outcome"]["kind"], "unproved")
        self.assertIn("bound", bounded["outcome"]["reason"])
        self.assertEqual(self.trace("empty_return")["outcome"]["kind"], "undefined")

    def test_invalid_pointer_truth_is_an_explicit_model_boundary(self):
        for profile in self.report["profiles"]:
            for name in ("dangling_pointer_bool", "dangling_pointer_not"):
                with self.subTest(profile=profile["id"], function=name):
                    outcome = self.trace(name, profile=profile)["outcome"]
                    self.assertEqual(outcome["kind"], "incomplete")
                    self.assertIn("invalid pointer value", outcome["reason"])

    def test_main_fallthrough_and_macro_braces_follow_actual_ast_semantics(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            source = root / "src/cases.cc"
            source.write_text("#define OPEN {\nint macro_body() OPEN return 1; }\nint main() {}\n")
            report = extract(root, selected_profiles=["c++23-dev"])
            functions = {function["qualified_name"]: function for function in report["profiles"][0]["functions"]}
            for name, expected in (("main", 0), ("macro_body", 1)):
                self.assertEqual(functions[name]["extraction_status"], "extracted")
                self.assertEqual(execute(report, "c++23-dev", functions[name]["id"], [])["outcome"], {"kind": "normal", "value": expected})
            native = root / "main"
            run(os.environ.get("CLANGXX", "clang++"), "-std=c++23", str(source), "-o", str(native))
            self.assertEqual(run(str(native)).returncode, 0)
            source.write_text("#define OPEN {\nint variadic(int n, ...) OPEN return n; }\n")
            variadic = extract(root, selected_profiles=["c++23-dev"])["profiles"][0]["functions"][0]
            self.assertEqual(variadic["extraction_status"], "unsupported")
            self.assertIn("variadic", variadic["unsupported"][0]["reason"])

    def test_cxx26_erroneous_behavior_is_not_mislabeled_undefined(self):
        self.assertEqual(self.trace("automatic_uninitialized")["outcome"]["kind"], "undefined")
        profile = next(profile for profile in self.report["profiles"] if profile["id"] == "c++26-dev")
        self.assertEqual(self.trace("automatic_uninitialized", profile=profile)["outcome"]["kind"], "erroneous")

    def test_transitive_missing_unsupported_and_unproved_dependencies(self):
        functions = self.functions()
        for name in ("missing", "missing_caller", "missing_outer"):
            self.assertEqual(functions[name]["closure_status"], "incomplete")
        for name in ("unsupported_switch", "unsupported_caller", "unsupported_outer"):
            self.assertEqual(functions[name]["closure_status"], "unsupported")
        self.assertEqual(functions["internal_call"]["proof_status"], "unproved")
        self.assertEqual(functions["recursive"]["proof_status"], "unproved")
        self.assertTrue(functions["internal_call"]["dependencies"])
        self.assertEqual(self.trace("missing_outer", [1])["outcome"]["kind"], "incomplete")
        self.assertEqual(self.trace("unsupported_outer", [1])["outcome"]["kind"], "incomplete")
        for name in ("nontrivial_lifetime", "arrays", "floating", "unspecified_effects", "computed_noexcept", "uninitialized_friendly", "thread_storage", "cast_aliasing", "parameter_attribute"):
            self.assertEqual(functions[name]["extraction_status"], "unsupported", functions[name])
            self.assertIsNone(functions[name]["body"])
            self.assertTrue(functions[name]["unsupported"][0]["reason"])

    def test_external_dependency_requires_an_explicit_assumption(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "vendor").mkdir()
            (root / "vendor/external.hh").write_text("int external_value(int);\n")
            (root / "src/cases.cc").write_text('#include "../vendor/external.hh"\nint caller(int x) { return external_value(x); }\n')
            report = extract(root, selected_profiles=["c++23-dev"])
            caller = report["profiles"][0]["functions"][0]
            self.assertEqual(caller["extraction_status"], "extracted")
            self.assertEqual(caller["closure_status"], "incomplete")
            self.assertEqual(caller["dependencies"][0]["status"], "assumption-required")
            self.assertFalse(caller["dependencies"][0]["used_as_axiom"])

    def test_shared_cursor_discovery_keeps_hidden_and_generic_lambda_definitions(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/cases.cc").write_text("""
int lambdas(int x) {
    auto nested = [inner = [](int n) { return n + 1; }](int n) { return inner(n); };
    auto generic = [](auto n) { return n; };
    return generic(nested(x));
}
""")
            source = inventory(root, root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                               ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"],
                               selected_profiles=["c++23-dev"])
            report = extract(root, selected_profiles=["c++23-dev"])
            functions = report["profiles"][0]["functions"]
            self.assertEqual({function["id"] for function in functions},
                             {entry["id"] for entry in source["profiles"][0]["functions"]})
            lambdas = [entry for entry in source["profiles"][0]["functions"] if entry["kind"] == "LambdaCallOperator"]
            self.assertEqual(len(lambdas), 3)
            for entry in lambdas:
                function = next(function for function in functions if function["id"] == entry["id"])
                self.assertEqual(function["extraction_status"], "unsupported")
                self.assertTrue(function["observing_contexts"])
                self.assertIn("member/template", function["unsupported"][0]["reason"])

    def test_excluded_wrapper_translation_unit_requires_explicit_opt_in(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/api.hh").write_text("inline int header_function(int x) { return x + 1; }\n")
            (root / "build").mkdir()
            (root / "build/wrapper.cc").write_text('#include "../src/api.hh"\nint wrapper() { return header_function(3); }\n')
            (root / "compile_commands.json").write_text(json.dumps([
                {"directory": str(root), "file": "build/wrapper.cc", "arguments": ["clang++", "-c", "build/wrapper.cc"]}]))
            excluded = extract(root, selected_profiles=["c++23-dev"])
            self.assertEqual(excluded["profiles"][0]["status"], "unexamined")
            command = [sys.executable, "-m", "cpp_contracts.ir", "--source-root", str(root),
                       "--compilation-database", str(root / "compile_commands.json"),
                       "--profiles", str(ENVIRONMENT / "profiles.json"),
                       "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"),
                       "--profile", "c++23-dev", "--output", str(root / "unexamined.json")]
            result = subprocess.run(command, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(json.loads((root / "unexamined.json").read_text())["profiles"][0]["status"], "unexamined")
            report = extract(root, selected_profiles=["c++23-dev"], parse_excluded_translation_units=True)
            functions = report["profiles"][0]["functions"]
            self.assertEqual([function["qualified_name"] for function in functions], ["header_function"])
            self.assertEqual(functions[0]["extraction_status"], "extracted")
            self.assertEqual(execute(report, "c++23-dev", functions[0]["id"], [3])["outcome"], {"kind": "normal", "value": 4})

    def test_source_edit_invalidates_same_revision_and_identity(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            before = extract(root, selected_profiles=["c++23-dev"])
            path = root / "src/cases.cc"
            path.write_text(path.read_text().replace("int plus_one(int x) { return x + 1; }", "int plus_one(int x) { return x + 2; }"))
            after = extract(root, selected_profiles=["c++23-dev"])
            old = next(function for function in before["profiles"][0]["functions"] if function["qualified_name"] == "specimen::plus_one")
            new = next(function for function in after["profiles"][0]["functions"] if function["id"] == old["id"])
            self.assertNotEqual(old["source_fingerprint"], new["source_fingerprint"])
            self.assertNotEqual(old["ir_fingerprint"], new["ir_fingerprint"])
            self.assertNotEqual(old["dependency_fingerprint"], new["dependency_fingerprint"])

    def test_source_race_fails_without_publishing_partial_bodies(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            original = IRClang.parse

            def changed(clang, path, arguments):
                source = root / "src/cases.cc"
                source.write_text(source.read_text() + "\nint changed_during_extraction() { return 1; }\n")
                return original(clang, path, arguments)

            with patch.object(IRClang, "parse", changed):
                report = extract(root, selected_profiles=["c++23-dev"])
            profile = report["profiles"][0]
            self.assertEqual(profile["status"], "tool-error")
            self.assertEqual(profile["functions"], [])
            self.assertIn("changed", profile["reason"])

    def test_separately_compiled_callee_invalidates_caller_ir_key(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/cases.cc").write_text("int callee(int); int caller(int x) { return callee(x); }\n")
            callee = root / "src/other.cc"
            callee.write_text("int callee(int x) { return x + 1; }\n")
            database = root / "compile_commands.json"
            commands = json.loads(database.read_text())
            commands.append({"directory": str(root), "file": "src/other.cc", "arguments": ["clang++", "-c", "src/other.cc"]})
            database.write_text(json.dumps(commands))
            before = extract(root, selected_profiles=["c++23-dev"])
            old = next(function for function in before["profiles"][0]["functions"] if function["qualified_name"] == "caller")
            self.assertEqual(old["closure_status"], "extracted")
            callee.write_text("int callee(int x) { return x + 2; }\n")
            after = extract(root, selected_profiles=["c++23-dev"])
            new = next(function for function in after["profiles"][0]["functions"] if function["id"] == old["id"])
            self.assertEqual(old["source_fingerprint"], new["source_fingerprint"])
            self.assertEqual(old["dependency_fingerprint"], new["dependency_fingerprint"])
            self.assertNotEqual(old["ir_fingerprint"], new["ir_fingerprint"])

    def test_implementation_change_invalidates_ir_under_same_schema(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/cases.cc").write_text("int plus(int x) { return x + 1; }\n")
            before = extract(root, selected_profiles=["c++23-dev"])
            identity = implementation_identity()
            identity["fingerprint"] = "changed-extractor-implementation"
            with patch("cpp_contracts.ir.extract.implementation_identity", return_value=identity):
                after = extract(root, selected_profiles=["c++23-dev"])
            old, new = before["profiles"][0]["functions"][0], after["profiles"][0]["functions"][0]
            self.assertEqual(before["schema_version"], after["schema_version"])
            self.assertEqual(old["source_fingerprint"], new["source_fingerprint"])
            self.assertNotEqual(old["ir_fingerprint"], new["ir_fingerprint"])
            with self.assertRaisesRegex(IRError, "implementation changed"):
                execute(after, "c++23-dev", new["id"], [1])

    def test_opt_in_extension_keeps_shared_provenance_linking_and_core_identity(self):
        class ObservedLowerer(Lowerer):
            observations = 0

            def lower(self, cursor):
                type(self).observations += 1
                lowered = super().lower(cursor)
                for node in walk_nodes(lowered[2]):
                    if node["op"] == "scope":
                        node["cleanup"]["transition"] = "test-extension-cleanup"
                return lowered

        class Extension:
            Lowerer = ObservedLowerer
            semantics = "cpp-contracts.test-source-extraction.v1"
            schema_version = SCHEMA_VERSION

            @staticmethod
            def implementation_identity():
                return {"fingerprint": "test-extension-version-one", "configuration": "actual-scalar-AST"}

            @staticmethod
            def validate(report):
                def descriptors(node, *, type_validator):
                    if node["op"] == "scope":
                        if node["cleanup"]["transition"] != "test-extension-cleanup":
                            raise IRError("missing extension cleanup")
                        scalar = copy.deepcopy(node)
                        scalar["cleanup"]["transition"] = "end-scalar-lifetime"
                        validate_node_descriptors(scalar, type_validator=type_validator)
                    else:
                        validate_node_descriptors(node, type_validator=type_validator)
                return validate(report, semantics=Extension.semantics, node_descriptor_validator=descriptors)

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/cases.cc").write_text("int leaf(int x) { return x + 1; } int caller(int x) { return leaf(x); }\n")
            report = extract(root, selected_profiles=["c++23-dev"], extension=Extension)
            self.assertEqual(ObservedLowerer.observations, 2)
            caller = next(function for function in report["profiles"][0]["functions"] if function["qualified_name"] == "caller")
            self.assertEqual(caller["proof_status"], "unproved")
            self.assertEqual(caller["dependencies"][0]["status"], "unproved")
            self.assertFalse(caller["dependencies"][0]["used_as_axiom"])
            self.assertEqual(report["implementation"]["core"]["fingerprint"], implementation_identity()["fingerprint"])
            self.assertEqual(report["implementation"], current_implementation(extension=Extension))
            self.assertEqual(current_implementation(), implementation_identity())
            with self.assertRaisesRegex(IRError, "cleanup descriptor"):
                validate(report, semantics=Extension.semantics)
            with self.assertRaises(IRError):
                validate(report)
            with self.assertRaises(IRError):
                execute(report, "c++23-dev", caller["id"], [1])
            changed_core = implementation_identity()
            changed_core["fingerprint"] = "changed-core-version"
            with patch("cpp_contracts.ir.extract.implementation_identity", return_value=changed_core):
                changed = extract(root, selected_profiles=["c++23-dev"], extension=Extension)
            self.assertNotEqual(report["implementation"]["fingerprint"], changed["implementation"]["fingerprint"])
            new_caller = next(function for function in changed["profiles"][0]["functions"] if function["id"] == caller["id"])
            self.assertNotEqual(caller["ir_fingerprint"], new_caller["ir_fingerprint"])
            with self.assertRaisesRegex(IRError, "extension descriptor"):
                extract(root, selected_profiles=["c++23-dev"], extension=object())

    def test_scalar_lowering_skips_compilation_context_copies(self):
        with patch("cpp_contracts.ir.extract.copy", wraps=copy) as copies:
            profile = extract(self.root, selected_profiles=["c++23-dev"])["profiles"][0]
        functions = self.functions(profile)
        self.assertEqual(functions["plus_one"]["extraction_status"], "extracted")
        self.assertEqual(functions["unsupported_switch"]["extraction_status"], "unsupported")
        for name in ("plus_one", "unsupported_switch"):
            self.assertEqual(len(functions[name]["observing_contexts"]), 1)

        # The role receipt is copied when building a context and the entire
        # context used to be copied again for every admitted definition.
        for call in copies.deepcopy.call_args_list:
            value = call.args[0]
            if isinstance(value, dict):
                self.assertNotEqual(value.get("kind"), "native-associated-roles")
                self.assertNotIn("native_roles", value)

    def test_extension_source_context_identifies_actual_tu_and_profile(self):
        observations = []

        class ContextLowerer(Lowerer):
            def lower(self, cursor):
                observations.append({"id": self.entry["id"], "name": self.entry["qualified_name"],
                                     "merged_contexts": list(self.entry["translation_units"]),
                                     "active": copy.deepcopy(self.source_context)})
                if self.entry["qualified_name"] == "shared":
                    # Adapter-owned retained data cannot corrupt later parses or
                    # another function's evidence in the same translation unit.
                    self.source_context["arguments"].clear()
                    self.source_context["dependencies"].clear()
                    self.source_context["native_roles"]["vfs"]["files"].clear()
                return super().lower(cursor)

        class Extension:
            Lowerer = ContextLowerer
            semantics = "cpp-contracts.test-active-context.v1"
            schema_version = SCHEMA_VERSION

            def __bool__(self):
                # Only None disables the extension.
                return False

            @staticmethod
            def implementation_identity():
                return {"fingerprint": "test-active-context-lowerer"}

            @staticmethod
            def validate(report):
                return validate(report, semantics=Extension.semantics)

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/cases.cc").unlink()
            (root / "src/shared.hh").write_text("inline int shared(int value) { return value + 1; }\n")
            commands = []
            for name, define in (("first", 1), ("second", 2)):
                (root / ("src/" + name + ".cc")).write_text('#include "shared.hh"\nint ' + name + '() { return shared(OBSERVER); }\n')
                commands.append({"directory": str(root), "file": "src/" + name + ".cc",
                                 "arguments": ["clang++", "-DOBSERVER=" + str(define), "-c", "src/" + name + ".cc"]})
            (root / "compile_commands.json").write_text(json.dumps(commands))
            expected = inventory(root, root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                                 ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"])
            report = extract(root, extension=Extension())
            self.assertTrue(all(profile["status"] == "extracted" for profile in report["profiles"]), report)
            expected_by_context = {(profile["id"], tu["context"]): tu for profile in expected["profiles"]
                                   for tu in profile["translation_units"] if tu["status"] == "parsed"}
            self.assertEqual(len(observations), 24)
            shared = [item for item in observations if item["name"] == "shared"]
            self.assertEqual(len(shared), 12)
            self.assertEqual(len({item["id"] for item in shared}), 1)
            self.assertEqual({(item["active"]["profile_id"], item["active"]["context"]) for item in observations}, set(expected_by_context))
            for item in observations:
                active = item["active"]
                evidence = expected_by_context[(active["profile_id"], active["context"])]
                self.assertEqual(active["translation_unit"], evidence["file"])
                self.assertEqual(active["arguments"], evidence["arguments"])
                self.assertEqual(active["dependencies"], evidence["dependencies"])
                self.assertEqual(active["native_roles"], evidence["native_roles"])
                self.assertIn("-working-directory=" + active["working_directory"], active["arguments"])
                define = "-DOBSERVER=1" if active["translation_unit"] == "src/first.cc" else "-DOBSERVER=2"
                self.assertIn(define, active["arguments"])
                self.assertEqual(len(item["merged_contexts"]), 2 if item["name"] == "shared" else 1)
                self.assertIn(active["context"], item["merged_contexts"])
                self.assertEqual(json.loads(json.dumps(active)), active)
                profile = next(profile for profile in report["profiles"] if profile["id"] == active["profile_id"])
                function = next(function for function in profile["functions"] if function["id"] == item["id"])
                self.assertEqual(function["extraction_status"], "extracted")
                self.assertEqual(set(function["observing_contexts"]), set(item["merged_contexts"]))
                expected_profile = next(candidate for candidate in expected["profiles"] if candidate["id"] == profile["id"])
                self.assertEqual(profile["input_fingerprint"], expected_profile["input_fingerprint"])

    def test_replacement_allocators_are_not_internal_axioms(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            path = root / "src/cases.cc"
            path.write_text(path.read_text() + "\nvoid* operator new(unsigned long size) { throw 1; }\n")
            report = extract(root, selected_profiles=["c++23-dev"])
            function = next(function for function in report["profiles"][0]["functions"] if function["qualified_name"] == "specimen::heap_roundtrip")
            self.assertEqual(function["extraction_status"], "unsupported")
            self.assertIn("replacement", function["unsupported"][0]["reason"])

    def test_unexamined_invalid_parse_and_nonstandard_arithmetic_profiles(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            report = extract(root, selected_profiles=["c++23-dev"])
            self.assertEqual(sum(profile["status"] == "unexamined" for profile in report["profiles"]), 5)
            database = root / "compile_commands.json"
            commands = json.loads(database.read_text())
            for flag in ("-fwrapv", "-ftrivial-auto-var-init=zero"):
                commands[0]["arguments"].append(flag)
                database.write_text(json.dumps(commands))
                report = extract(root, selected_profiles=["c++23-dev"])
                self.assertEqual(report["profiles"][0]["status"], "unsupported")
                self.assertEqual(report["profiles"][0]["functions"], [])
                commands[0]["arguments"].pop()
            database.write_text(json.dumps(commands))
            (root / "src/cases.cc").write_text("int malformed( {\n")
            report = extract(root, selected_profiles=["c++23-dev"])
            self.assertEqual(report["profiles"][0]["status"], "unsupported")
            self.assertEqual(report["profiles"][0]["functions"], [])

    def test_schema_and_entry_domain_errors_are_explicit(self):
        malformed = copy.deepcopy(self.report)
        malformed["semantics"] = "unknown"
        with self.assertRaises(IRError):
            validate(malformed)
        for level in ("body", "nested"):
            malformed = copy.deepcopy(self.report)
            function = next(function for function in malformed["profiles"][0]["functions"] if function["qualified_name"] == "specimen::plus_one")
            node = function["body"] if level == "body" else function["body"]["statements"][0]["value"]
            del node["op"]
            with self.subTest(level=level), self.assertRaisesRegex(IRError, "discriminator"):
                validate(malformed)
            with self.assertRaises(IRError):
                execute(malformed, "c++23-dev", function["id"], [1])
        malformed = copy.deepcopy(self.report)
        function = next(function for function in malformed["profiles"][0]["functions"] if function["body"])
        function["body"]["arbitrary"] = True
        with self.assertRaises(IRError):
            validate(malformed)
        with self.assertRaises(IRError):
            self.trace("plus_one", [2147483648])
        with self.assertRaises(IRError):
            self.trace("wrap", [-1])
        with self.assertRaises(IRError):
            self.trace("plus_one", [], step_limit=0)

    def test_execution_bounds_require_positive_integer_indices(self):
        for bound in (float("inf"), float("nan"), 1.5, True, "10", None, 0, -1):
            with self.subTest(step_limit=bound), self.assertRaisesRegex(IRError, "execution bound"):
                self.trace("plus_one", [1], step_limit=bound)
        for index in (float("inf"), float("nan"), 1.5, True, "1", 0, -1):
            with self.subTest(allocation_failure_at=index), self.assertRaisesRegex(IRError, "execution bound"):
                self.trace("heap_zero", allocation_failure_at=index)
        self.assertEqual(self.trace("heap_zero", allocation_failure_at=1)["outcome"]["kind"], "exception")

    def test_contradictory_serialized_extraction_states_cannot_execute(self):
        for status in ("unsupported", "incomplete"):
            for result in (None, {"kind": "void"}):
                malformed = copy.deepcopy(self.report)
                function = next(function for function in malformed["profiles"][0]["functions"]
                                if function["qualified_name"] == "specimen::plus_one")
                function.update(extraction_status=status, closure_status="extracted", body=None, result_type=result)
                with self.subTest(status=status, result=result):
                    with self.assertRaisesRegex(IRError, "requires an extracted function body"):
                        validate(malformed)
                    with self.assertRaises(IRError):
                        execute(malformed, "c++23-dev", function["id"], [1])
                function["closure_status"] = status
                self.assertEqual(execute(malformed, "c++23-dev", function["id"], [1])["outcome"]["kind"], "incomplete")

        malformed = copy.deepcopy(self.report)
        function = next(function for function in malformed["profiles"][0]["functions"]
                        if function["qualified_name"] == "specimen::discarded_statement")
        discard = next(node for node in walk_nodes(function["body"]) if node["op"] == "discard")
        discard["place"] = None
        with self.assertRaisesRegex(IRError, "exactly one"):
            validate(malformed)

    def test_cli_writes_inspectable_ir_and_never_reuses_stale_success(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            source = root / "src/cases.cc"
            source.write_text("int plus(int x) { return x + 1; }\n")
            output = root / "_build/ir.json"
            command = [sys.executable, "-m", "cpp_contracts.ir", "--source-root", str(root),
                       "--compilation-database", str(root / "compile_commands.json"),
                       "--profiles", str(ENVIRONMENT / "profiles.json"),
                       "--toolchain-lock", str(ENVIRONMENT / "toolchain.lock.json"),
                       "--profile", "c++23-dev", "--output", str(output)]
            result = subprocess.run(command, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(output.read_text())["profiles"][0]["functions"][0]["proof_status"], "unproved")
            previous = output.read_bytes()
            invalid_arguments = command.copy()
            index = invalid_arguments.index("--toolchain-lock")
            del invalid_arguments[index:index + 2]
            result = subprocess.run(invalid_arguments, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(output.read_bytes(), previous)
            source.write_text("int malformed( {\n")
            result = subprocess.run(command, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(json.loads(output.read_text())["profiles"][0]["functions"], [])
            command[command.index("--toolchain-lock") + 1] = str(root / "missing-lock.json")
            result = subprocess.run(command, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 2)
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
