"""Actual C++ async-body extraction and native supplemental evidence."""

import base64
import copy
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

from cpp_contracts.asynchronous import (
    assess_async_entry, current_implementation, execute, extract_async, inspect_entry, validate,
)
from cpp_contracts.lifetime import schema as lifetime_schema
from cpp_contracts.inventory import inventory
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError, validate as scalar_validate
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime.lower import LifetimeLowerer


FIXTURES = Path(__file__).parent / "fixtures/asynchronous"
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


def run(*arguments, **options):
    options.setdefault("timeout", 60)
    return subprocess.run(arguments, text=True, capture_output=True, check=True, **options)


def prepare(root):
    shutil.copytree(FIXTURES, root, dirs_exist_ok=True)
    (root / ".gitignore").write_text("_build/\n")
    (root / "compile_commands.json").write_text(json.dumps([
        {"directory": str(root), "file": "src/" + name, "arguments": ["clang++", "-c", "src/" + name]}
        for name in ("protocol.cc", "coroutines.cc")]))
    run("git", "init", "-q", str(root))
    run("git", "-C", str(root), "add", ".")
    run("git", "-C", str(root), "-c", "commit.gpgsign=false", "-c", "user.name=Async fixture",
        "-c", "user.email=async@example.invalid", "commit", "-qm", "Record actual async fixture bodies")


def extract(root, **options):
    return extract_async(root, root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                         ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"], **options)


@unittest.skipUnless(os.environ.get("LIBCLANG_LIBRARY"), "pinned libclang required")
class AsyncContextTests(unittest.TestCase):
    def test_only_context_readers_copy_their_own_translation_unit(self):
        retained = {}
        lower = LifetimeLowerer.lower

        def observe(lowerer, cursor):
            retained[lowerer.entry["qualified_name"]] = lowerer
            return lower(lowerer, cursor)

        def context_copies():
            return [call.args[0]["translation_unit"] for call in copies.deepcopy.call_args_list
                    if isinstance(call.args[0], dict) and "native_roles" in call.args[0]]

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prepare(root)
            (root / "src/protocol.cc").write_text("int first() { return 1; } int second() { return 2; }\n")
            (root / "src/coroutines.cc").write_text(
                "struct Box { int value; }; int read_box(Box &box) { return box.value; }\n")
            with patch.object(LifetimeLowerer, "lower", observe), \
                    patch("cpp_contracts.ir.extract.copy", wraps=copy) as copies:
                analysis = extract(root, selected_profiles=["c++23-dev"])
                self.assertEqual(context_copies(), ["src/coroutines.cc"])
                functions = {f["qualified_name"]: f for f in analysis["ir"]["profiles"][0]["functions"]}
                boundary = functions["read_box"]["body"]
                self.assertEqual(boundary["op"], "borrowed-entry-boundary")
                self.assertEqual(boundary["descriptor"]["source_context"], retained["read_box"].source_context)

                # Read after both parses have closed. Each scalar must still see its own unit.
                first = retained["first"].source_context
                self.assertEqual(first["translation_unit"], "src/protocol.cc")
                expected = copy.deepcopy(first)
                first["dependencies"][0]["sha256"] = "changed"
                first["native_roles"].clear()
                first["arguments"].clear()
                self.assertIs(retained["first"].source_context, first)
                self.assertEqual(retained["second"].source_context, expected)
                self.assertEqual(context_copies(), ["src/coroutines.cc", "src/protocol.cc", "src/protocol.cc"])


@unittest.skipUnless(os.environ.get("LIBCLANG_LIBRARY"), "pinned libclang required")
class AsyncTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.root = Path(retained).resolve() / "source"
            cls.root.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.root = Path(cls.temporary.name)
        prepare(cls.root)
        with patch.object(lifetime_schema, "validate", wraps=lifetime_schema.validate) as validator:
            cls.analysis = extract(cls.root)
            cls.extraction_validations = validator.call_count
        if retained:
            (cls.root.parent / "analysis.json").write_text(json.dumps(cls.analysis, indent=2) + "\n")
        cls.native = {}
        build = cls.root / "_build"
        build.mkdir()
        definitions = json.loads((ENVIRONMENT / "profiles.json").read_text())
        for profile in cls.analysis["ir"]["profiles"]:
            dialect, mode = profile["id"].rsplit("-", 1)
            output = build / profile["id"]
            # Dead stripping removes the intentionally unavailable runtime
            # dependency. No native call or trace for it is claimed.
            run(os.environ.get("CLANGXX", "clang++"), "-std=" + dialect, "--target=" + definitions["target"],
                "-march=" + definitions["cpu"], *definitions["modes"][mode], "-ffunction-sections", "-Wl,--gc-sections",
                str(cls.root / "src/protocol.cc"), str(cls.root / "src/coroutines.cc"), str(cls.root / "driver.cc"),
                "-o", str(output))
            cls.native[profile["id"]] = output
        cls.sanitized = build / "sanitized"
        run(os.environ.get("CLANGXX", "clang++"), "-std=c++23", "-O1", "-g", "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-ffunction-sections", "-Wl,--gc-sections",
            str(cls.root / "src/protocol.cc"), str(cls.root / "src/coroutines.cc"), str(cls.root / "driver.cc"),
            "-o", str(cls.sanitized))

    def functions(self, profile=None):
        profile = profile or self.analysis["ir"]["profiles"][0]
        return {function["qualified_name"]: function for function in profile["functions"]}

    def trace(self, name, arguments=(), profile=None):
        profile = profile or self.analysis["ir"]["profiles"][0]
        return execute(self.analysis, profile["id"], self.functions(profile)["async_fixture::" + name]["id"], list(arguments))

    def test_one_lifetime_validation_per_extraction_and_trace(self):
        self.assertEqual(self.extraction_validations, 1)
        with patch.object(lifetime_schema, "validate", wraps=lifetime_schema.validate) as validator:
            for _ in range(2):
                validator.reset_mock()
                trace = self.trace("complete", [19])
                validator.assert_called_once_with(self.analysis["ir"])
                self.assertEqual(trace["source_artifact"], self.analysis["fingerprint"])
                self.assertEqual(trace["outcome"], {"kind": "normal", "value": 19})

    def test_trace_rechecks_other_profiles_after_artifact_mutation(self):
        analysis = copy.deepcopy(self.analysis)
        profile = analysis["ir"]["profiles"][0]
        function = self.functions(profile)["async_fixture::complete"]
        execute(analysis, profile["id"], function["id"], [19])
        other = analysis["ir"]["profiles"][-1]
        other["functions"].append(other["functions"][0])
        analysis["fingerprint"] = digest({k: v for k, v in analysis.items() if k != "fingerprint"})
        with self.assertRaisesRegex(IRError, "duplicate canonical function identity"):
            execute(analysis, profile["id"], function["id"], [19])

    def test_trace_rejects_substitution_at_machine_dispatch(self):
        def substitute(report, *args, validator, **options):
            validator(report.copy())

        with patch("cpp_contracts.lifetime.execute.execute_with_machine", side_effect=substitute):
            with self.assertRaisesRegex(IRError, "validated async IR"):
                self.trace("complete", [19])

    def test_trace_dispatches_the_validated_ir(self):
        from cpp_contracts.lifetime.execute import execute_with_machine

        with patch("cpp_contracts.lifetime.execute.execute_with_machine", wraps=execute_with_machine) as dispatch:
            self.trace("complete", [19])
        self.assertIs(dispatch.call_args.args[0], self.analysis["ir"])

    def test_actual_canonical_source_closures_never_intrinsic_or_axiom(self):
        original = inventory(self.root, self.root / "compile_commands.json", ENVIRONMENT / "profiles.json",
                             ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"])
        self.assertFalse(self.analysis["ir"]["source_dirty"])
        self.assertEqual(len(self.analysis["ir"]["profiles"]), 6)
        for profile, source in zip(self.analysis["ir"]["profiles"], original["profiles"]):
            self.assertEqual(profile["status"], "extracted", profile)
            self.assertEqual({item["id"] for item in profile["functions"]}, {item["id"] for item in source["functions"]})
            functions = self.functions(profile)
            for name in ("distinct_handles", "complete", "cancellation", "continuation_before", "transfer", "broken_transfer"):
                function = functions["async_fixture::" + name]
                self.assertEqual(function["closure_status"], "extracted", function)
                self.assertEqual(function["proof_status"], "unproved")
                self.assertTrue(function["dependencies"])
                self.assertTrue(all(not dep["used_as_axiom"] for dep in function["dependencies"]))
                for node in walk_nodes(function["body"]):
                    self.assertEqual(node["source"]["begin"]["file"], "src/protocol.cc")
            with self.assertRaises(IRError):
                scalar_validate(self.analysis["ir"])

    def test_native_differentials_completion_cancel_continuation_and_transfer(self):
        samples = {
            "distinct_handles": ([0], [19], [4294967295]),
            "complete": ([0], [19], [4294967295]),
            "continuation_before": ([0], [19], [4294967295]),
            "continuation_after": ([0], [19], [4294967295]),
            "observe_continuation_before": ([0], [19], [4294967295]),
            "observe_continuation_after": ([0], [19], [4294967295]),
            "exceptional_completion": ([0], [19], [4294967295]),
            "transfer": ([0], [1], [4294967295]),
            "transferred_resource": ([0], [1], [4294967295]),
            "cancellation": ([],), "never_dispatched": ([],),
        }
        for profile in self.analysis["ir"]["profiles"]:
            for name, arguments_list in samples.items():
                for arguments in arguments_list:
                    with self.subTest(profile=profile["id"], name=name, arguments=arguments):
                        trace = self.trace(name, arguments, profile)
                        self.assertEqual(trace["outcome"]["kind"], "normal", trace)
                        actual = run(str(self.native[profile["id"]]), name, *map(str, arguments)).stdout
                        self.assertEqual(actual, "normal:" + str(trace["outcome"]["value"]))
                        self.assertEqual(trace["proof_status"], "unproved")
                        self.assertFalse(trace["progress"]["checked"])
                        self.assertEqual(trace["live_resources"], [])

    def test_wrong_shard_transfer_and_duplicate_completion_are_source_rejected(self):
        errors = {"wrong_shard": 41, "missing_transfer": 47, "broken_transfer": 49, "wrong_resource_shard": 51,
                  "duplicate_completion": 42, "cancel_then_complete": 42,
                  "abandoned_promise": 63, "cancelled_future": 64, "consumed_future": 65}
        for profile in self.analysis["ir"]["profiles"]:
            for name, value in errors.items():
                with self.subTest(profile=profile["id"], name=name):
                    trace = self.trace(name, profile=profile)
                    self.assertEqual(trace["outcome"]["kind"], "exception", trace)
                    self.assertEqual(trace["outcome"]["value"], value)
                    self.assertEqual(trace["proof_status"], "unproved")
                    self.assertEqual(run(str(self.native[profile["id"]]), name).stdout, "exception:" + str(value))
                    expected_destructors = 2 if name in {"abandoned_promise", "cancelled_future", "consumed_future"} else 1
                    self.assertEqual(sum(event["event"] == "destructor-end" for event in trace["trace"]), expected_destructors)

    def test_unknown_runtime_and_coroutine_callees_do_not_gain_proved_status(self):
        for profile in self.analysis["ir"]["profiles"]:
            functions = self.functions(profile)
            runtime = functions["async_fixture::runtime_dependency"]
            self.assertEqual(runtime["closure_status"], "incomplete", runtime)
            inspected = inspect_entry(self.analysis, profile["id"], runtime["id"])
            self.assertEqual(inspected["safety"]["status"], "incomplete")
            self.assertEqual(self.trace("runtime_dependency", profile=profile)["outcome"]["kind"], "incomplete")
            for name in ("suspend_with_owner", "resume_and_cleanup", "cancel_suspended", "destroy_before_start"):
                function = functions["coroutine_fixture::" + name]
                self.assertEqual(function["closure_status"], "unsupported", function)
                self.assertEqual(inspect_entry(self.analysis, profile["id"], function["id"])["safety"]["status"], "unsupported")

    def test_real_coroutine_ast_buffers_and_native_frame_cleanup(self):
        evidence = self.analysis["coroutine_evidence"]
        self.assertTrue(evidence)
        for item in evidence:
            self.assertEqual(item["status"], "unsupported")
            context = item["compilation_context"]
            self.assertEqual(context["status"], "captured")
            profile = next(profile for profile in self.analysis["ir"]["profiles"] if profile["id"] == context["profile_id"])
            function = next(function for function in profile["functions"] if function["id"] == item["function"])
            self.assertIn(context["context"], function["observing_contexts"])
            self.assertEqual(context["translation_unit"], "src/coroutines.cc")
            self.assertEqual(context["toolchain"], self.analysis["ir"]["toolchain"])
            self.assertEqual(context["profile_input_fingerprint"], profile["input_fingerprint"])
            self.assertEqual(context["source_revision"], self.analysis["ir"]["source_revision"])
            self.assertEqual(context["source_dirty"], self.analysis["ir"]["source_dirty"])
            self.assertIn("-working-directory=" + str(self.root), context["arguments"])
            buffer = base64.b64decode(item["source_buffer"]["bytes_base64"])
            self.assertEqual(buffer, (self.root / "src/coroutines.cc").read_bytes())
            self.assertEqual(hashlib.sha256(buffer).hexdigest(), item["source_buffer"]["sha256"])
            self.assertEqual(item["ast"]["kind"], "UnexposedStmt")
            pending = [item["ast"]]
            names = set()
            while pending:
                node = pending.pop()
                if node["kind"] == "CallExpr":
                    names.add(node["spelling"])
                    self.assertIn("callee", node)
                pending.extend(node["children"])
            self.assertTrue({"await_ready", "await_suspend", "await_resume", "initial_suspend", "final_suspend",
                             "__builtin_coro_size", "__builtin_coro_frame", "operator new", "operator delete"} <= names, names)
        for profile in self.analysis["ir"]["profiles"]:
            for name, value in (("resume_and_cleanup", 1), ("cancel_suspended", 1), ("destroy_before_start", 0),
                                ("resume_temporary", 111), ("cancel_temporary", 101),
                                ("ready_temporary", 111), ("decline_suspension", 111)):
                self.assertEqual(run(str(self.native[profile["id"]]), name).stdout, "normal:" + str(value))

    def test_valid_native_frame_cleanup_and_source_allocation_failure(self):
        for name in ("resume_and_cleanup", "cancel_suspended", "destroy_before_start", "resume_temporary",
                     "cancel_temporary", "ready_temporary", "decline_suspension"):
            self.assertEqual(run(str(self.sanitized), name).returncode, 0)
        profile = self.analysis["ir"]["profiles"][0]
        function = self.functions(profile)["async_fixture::complete"]
        trace = execute(self.analysis, profile["id"], function["id"], [19], allocation_failure_at=1)
        self.assertEqual(trace["outcome"]["kind"], "exception")
        self.assertEqual(trace["outcome"]["exception_type"], {"kind": "external-exception", "cpp": "std::bad_alloc"})
        self.assertEqual(trace["live_resources"], [])
        self.assertEqual(trace["proof_status"], "unproved")

    def test_actual_awaiter_roles_temporary_destructors_and_canonical_callee_bodies(self):
        nontrivial = 0
        for evidence in self.analysis["coroutine_evidence"]:
            plan = evidence["frame_plan"]
            self.assertEqual(plan["status"], "unproved-operation-map")
            self.assertEqual([item["phase"] for item in plan["awaits"]], ["body", "initial", "final"])
            self.assertFalse(plan["progress"]["inferred_from_safety"])
            self.assertTrue(plan["blockers"])
            definitions = {item["id"]: item for item in evidence["callees"]}
            body = next(item for item in plan["awaits"] if item["phase"] == "body")
            for role in ("await_ready", "await_suspend", "await_resume"):
                call = body["calls"][role]
                self.assertEqual(definitions[call["callee"]]["status"], "definition-captured")
                self.assertIn("ast", definitions[call["callee"]])
            self.assertEqual(len(plan["lexical_records"]), 1)
            destructor = plan["lexical_records"][0]["record"]["destructor"]
            self.assertEqual(definitions[destructor]["status"], "definition-captured")
            if body["suspend_transition"] == "suspend-if-true":
                nontrivial += 1
                storage = body["storage"]
                self.assertTrue(storage["retained_while_suspended"])
                self.assertEqual(storage["record"]["destructor_status"], "explicit")
                self.assertEqual(definitions[storage["record"]["destructor"]]["status"], "definition-captured")
            self.assertTrue(any(item["status"] == "definition-unavailable" for item in definitions.values()))
        self.assertEqual(nontrivial, 6)

    def test_safety_does_not_infer_progress_from_an_undispatched_message(self):
        profile = self.analysis["ir"]["profiles"][0]
        function = self.functions(profile)["async_fixture::never_dispatched"]
        assumptions = ["the destination scheduler eventually dispatches each queued message"]
        report = inspect_entry(self.analysis, profile["id"], function["id"], progress_assumptions=assumptions)
        self.assertEqual(report["safety"]["status"], "unproved")
        self.assertEqual(report["safety"]["external_assumptions"], ["standard-scalar-allocation-v1"])
        self.assertEqual(report["progress"]["scheduling_assumptions"], assumptions)
        self.assertEqual(report["progress"]["status"], "unproved")
        self.assertFalse(report["progress"]["checked"])
        self.assertEqual(self.trace("never_dispatched")["outcome"]["value"], 0)

    def test_source_mutation_and_renaming_preserve_body_dependence(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            prepare(root)
            before = extract(root, selected_profiles=["c++23-debug"])
            source = root / "src/protocol.cc"
            text = source.read_text().replace("State", "ProtocolStorage").replace("promise_set_value", "fulfill_source")
            source.write_text(text)
            after = extract(root, selected_profiles=["c++23-debug"])
            self.assertNotEqual(before["fingerprint"], after["fingerprint"])
            profile = next(item for item in after["ir"]["profiles"] if item["id"] == "c++23-debug")
            function = next(item for item in profile["functions"] if item["qualified_name"] == "async_fixture::complete")
            self.assertEqual(function["closure_status"], "extracted")
            self.assertEqual(execute(after, "c++23-debug", function["id"], [19])["outcome"], {"kind": "normal", "value": 19})
            self.assertTrue(any("fulfill_source" in item["qualified_name"] for item in profile["functions"]))

    def test_modified_source_artifact_is_not_accepted_as_current_evidence(self):
        changed = copy.deepcopy(self.analysis)
        changed["coroutine_evidence"][0]["source_buffer"]["bytes_base64"] = base64.b64encode(b"unrelated counterpart").decode()
        with self.assertRaises(IRError):
            validate(changed)
        def substituted(key, value):
            changed = copy.deepcopy(self.analysis)
            evidence = changed["coroutine_evidence"][0]
            evidence["compilation_context"][key] = value
            evidence["fingerprint"] = digest({key: value for key, value in evidence.items() if key != "fingerprint"})
            changed["fingerprint"] = digest({key: value for key, value in changed.items() if key != "fingerprint"})
            return changed
        context = self.analysis["coroutine_evidence"][0]["compilation_context"]
        toolchain = copy.deepcopy(context["toolchain"])
        toolchain["driver_executable"]["sha256"] = "0" * 64
        replacements = {"context": "another-translation-unit#another-command",
                        "profile_input_fingerprint": "0" * 64, "source_revision": "0" * 40,
                        "source_dirty": not context["source_dirty"], "toolchain": toolchain,
                        "arguments": [*context["arguments"], "-DUNOBSERVED_CONTEXT=1"]}
        for key, value in replacements.items():
            with self.subTest(field=key):
                with self.assertRaisesRegex(IRError, "current source/profile/toolchain binding"):
                    validate(substituted(key, value))


class AsyncValidationTests(unittest.TestCase):
    def setUp(self):
        self.function = {
            "id": "f", "extraction_status": "unsupported", "closure_status": "unsupported",
            "noexcept": False, "ir_fingerprint": "original", "source_fingerprint": "source",
            "dependency_fingerprint": "dependency", "observing_contexts": [], "parameters": [],
            "result_type": None, "body": None, "dependencies": [], "obligations": [], "assumptions": [],
        }
        self.profile = {"id": "c++23-debug", "status": "extracted", "functions": [self.function]}
        self.ir = {
            "kind": "verification-ir", "semantics": lifetime_schema.SEMANTICS,
            "schema_version": lifetime_schema.SCHEMA_VERSION, "implementation": current_implementation(),
            "profiles": [self.profile], "source_revision": "original",
        }
        self.analysis = {
            "kind": "async-source-development", "schema_version": 1, "proof_status": "unproved",
            "ir": self.ir, "coroutine_evidence": [],
        }
        self.analysis["fingerprint"] = digest(self.analysis)

    def test_rejects_malformed_fingerprint_before_traversal(self):
        shared = []
        for _ in range(16):
            shared = [shared, shared]
        self.analysis["fingerprint"] = self.analysis
        with self.assertRaises(IRError):
            validate(self.analysis)
        self.analysis["fingerprint"] = shared
        with patch("cpp_contracts.asynchronous._require_plain_data") as walk:
            with self.assertRaises(IRError):
                validate(self.analysis)
            walk.assert_not_called()

    def test_excessive_nesting_is_a_validation_error(self):
        nested = self.analysis["coroutine_evidence"]
        for _ in range(sys.getrecursionlimit()):
            nested.append([])
            nested = nested[0]
        with self.assertRaisesRegex(IRError, "nested too deeply"):
            validate(self.analysis)

    def test_rejects_cycles_in_ir_and_coroutine_evidence(self):
        self.ir["profiles"].append(self.ir)
        with self.assertRaisesRegex(IRError, "cyclic"):
            validate(self.analysis)
        self.ir["profiles"].pop()
        evidence = self.analysis["coroutine_evidence"]
        evidence.append(evidence)
        with self.assertRaisesRegex(IRError, "cyclic"):
            validate(self.analysis)

    def test_shared_subtrees_are_validated_again_on_the_next_call(self):
        shared = self.function["parameters"]
        self.function["dependencies"] = shared
        self.assertIs(validate(self.analysis), self.analysis)
        shared.append(object())
        with self.assertRaisesRegex(IRError, "plain"):
            validate(self.analysis)

    def test_rejects_temporary_mapping_that_mutates_shared_ir_on_release(self):
        class TemporaryAnalysis(dict):
            def __del__(self):
                function = self["ir"]["profiles"][0]["functions"][0]
                function.update(
                    extraction_status="extracted", closure_status="extracted",
                    result_type={"kind": "integer"},
                    body={"op": "return", "id": "r", "value": {"op": "literal", "id": "x", "value": 37}},
                )

        for operation, args, options in (
            (inspect_entry, (), {}),
            (assess_async_entry, (), {"candidate_safety_status": "proved", "mir_correspondence_status": "checked"}),
            (execute, ([],), {}),
        ):
            with self.subTest(operation=operation.__name__):
                # Pass a temporary so a shallow copy can release it before dispatch.
                analysis = copy.deepcopy(self.analysis)
                with self.assertRaisesRegex(IRError, "plain"):
                    operation(TemporaryAnalysis(analysis), self.profile["id"], "f", *args, **options)

    def test_rejects_outer_subclass_before_reading_fields(self):
        class ChangingAnalysis(dict):
            def __iter__(self):
                raise AssertionError("unexpected iteration")

            def __getitem__(self, key):
                raise AssertionError("unexpected field lookup")

        with self.assertRaisesRegex(IRError, "plain"):
            validate(ChangingAnalysis(self.analysis))

    def test_trace_rejects_changing_profiles_after_validation(self):
        replacement = dict(self.function, extraction_status="extracted", closure_status="extracted",
                           result_type={"kind": "integer"},
                           body={"op": "return", "id": "r", "value": {"op": "literal", "id": "x", "value": 37}})
        duplicate = dict(self.profile, functions=[self.function, replacement])

        class ChangingIR(dict):
            reads = 0

            def __getitem__(self, key):
                if key == "profiles":
                    self.reads += 1
                    if self.reads > 2:
                        return [duplicate]
                return super().__getitem__(key)

        self.analysis["ir"] = ChangingIR(self.ir)
        with self.assertRaisesRegex(IRError, "plain"):
            execute(self.analysis, self.profile["id"], "f", [])

    def test_rejects_subclasses_deep_in_the_artifact(self):
        class Functions(list):
            pass

        self.profile["functions"] = Functions([self.function])
        with self.assertRaisesRegex(IRError, "plain"):
            validate(self.analysis)


if __name__ == "__main__":
    unittest.main()
