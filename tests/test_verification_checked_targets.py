"""Dispatch selection conformance and real fresh-source component checks.

Mocked protocol tests below never represent proof acceptance. The separate
actual component test invokes the pinned AnTT and both kernels.
"""

import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.shared import cpp_adapter, scalar, schema
from cpp_contracts.verification import ProofTools, ScalarStrategy, VerificationError, assess_source_contracts, verify
from cpp_contracts.verification import check, generate, strategy
from cpp_contracts.verification.generate import Unsupported


class RecordingRefusal(ScalarStrategy):
    """Unit-only dispatch observer; produces no project, verdict or receipt."""
    def __init__(self, action=None):
        self.calls = []
        self.action = action

    def generate(self, ir, profile_id, target_id, *arguments):
        self.calls.append((profile_id, target_id))
        if self.action:
            self.action()
        raise Unsupported("unit-only dispatch refusal, no proof was attempted")


class SelectionShapeTests(unittest.TestCase):
    def test_partial_scope_never_promotes_even_a_successful_status_table(self):
        # A classification truth table, not checker receipts or proof evidence.
        ir = {"profiles": [{"id": "profile", "functions": [{"id": "a"}, {"id": "b"}]}]}
        for assumptions, full_status in (([], "proved"), (["boundary"], "conditional")):
            report = {"profiles": [{"status": "checked", "functions": [
                {"outcome": "proved"}, {"outcome": "conditional"}]}], "external_assumptions": assumptions}
            self.assertEqual(check._verification_status(report, ir, None, "full"), full_status)
            self.assertEqual(check._verification_status(report, ir, frozenset({("profile", "a")}), "full"),
                             "incomplete")
            self.assertEqual(check._verification_status(report, ir, frozenset({("profile", "a")}), "source-contracts"),
                             "unproved")

    def test_exact_nonempty_pairs_are_copied_and_malformed_values_refused(self):
        target = "clang:" + "a" * 64
        original = [["profile", target]]
        copied = check._checked_target_selection(original)
        original[0][0] = "changed"
        original.append(["other", target])
        self.assertEqual(copied, (("profile", target),))
        self.assertIsNone(check._checked_target_selection(None))
        for invalid in ([], (), {}, "profile", [("profile",)], [("profile", target, "extra")],
                        [("", target)], [(True, target)], [("profile", "not-canonical")],
                        [("profile", target.upper())], [("profile", target), ["profile", target]],
                        {("profile", target)}):
            with self.subTest(invalid=invalid), self.assertRaises(VerificationError):
                check._checked_target_selection(invalid)
        self.assertEqual(check._checked_target_selection([("profile", target)]), copied)
        class Pair(list):
            pass
        with self.assertRaises(VerificationError):
            check._checked_target_selection([Pair(["profile", target])])


class FreshSourceFixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        artifacts = os.environ.get("CPP_CONTRACTS_TARGET_ARTIFACTS")
        if artifacts:
            Path(artifacts).mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="checked-targets-", dir=artifacts,
                                                     delete=not bool(artifacts))
        if not artifacts:
            cls.addClassCleanup(cls.temporary.cleanup)
        cls.root = Path(cls.temporary.name)
        cls.source = cls.root / "entry.cc"
        cls.source.write_text("unsigned first(unsigned n) { return n; }\n"
                              "unsigned second(unsigned n) { return n + 1u; }\n"
                              "unsigned pending(unsigned n) { return n; }\n")
        database = cls.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(cls.root), "file": "entry.cc",
                                         "arguments": ["clang++", "-c", "entry.cc"]}]))
        environment = Path(__file__).resolve().parents[1] / "environment"
        cls.inputs = cls.root, database, environment / "profiles.json", environment / "toolchain.lock.json"
        cls.options = {"selected_profiles": ["c++23-dev"]}
        original = inventory(*cls.inputs, **cls.options)
        scaffold(original)
        sidecar = cls.root / "entry.cc.contracts.hpp"
        for entry in original["profiles"][0]["functions"]:
            if entry["qualified_name"] == "pending":
                continue
            declaration = stub(entry)[0]
            sidecar.write_text(sidecar.read_text().replace("//@ status pending\n" + declaration,
                "//@ status ready\n//@ requires true\n//@ ensures " +
                ("result == n" if entry["qualified_name"] == "first" else "true") +
                "\n//@ throws false\n//@ modifies nothing\n" + declaration))
        cls.fresh = check.source_inputs(*cls.inputs, **cls.options)
        cls.targets = {function["qualified_name"]: ("c++23-dev", function["id"])
                       for function in cls.fresh[0]["profiles"][0]["functions"]}
        cls.tools = ProofTools(Path("/opt/rattle/rattle"), Path(os.environ["ANTT"]),
                               Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]), timeout=45)

    def output(self):
        parent = Path(tempfile.mkdtemp(dir=self.root))
        return parent / "assessment"


class CheckedTargetProtocolTests(FreshSourceFixture):
    """Real Clang input snapshots, mocked tool identity, no proof authority."""
    def run_protocol(self, strategy, **options):
        with patch.object(check, "source_inputs", side_effect=lambda *a, **k: copy.deepcopy(self.fresh)), \
             patch.object(ProofTools, "identity", return_value={"backend": {"unit_only": True}}), \
             patch.object(ProofTools, "check", side_effect=AssertionError("unit protocol invoked proof tools")):
            return verify(*self.inputs, self.output(), self.tools, strategy=strategy, **self.options, **options)

    def test_default_none_is_identical_and_keeps_full_scope(self):
        first = self.run_protocol(RecordingRefusal())
        explicit = self.run_protocol(RecordingRefusal(), checked_targets=None)
        self.assertEqual(first, explicit)
        self.assertNotIn("checked_targets", first)
        self.assertTrue(all("checked_targets" not in row["binding"] for row in first["profiles"][0]["functions"]))
        self.assertEqual(len(first["profiles"][0]["functions"]), 3)

    def test_scalar_implementation_loaded_before_identity_capture(self):
        # This process already imported shared.scalar for the other tests.
        modules = subprocess.check_output([
            sys.executable, "-c",
            """import json, sys
from cpp_contracts.verification import check
def capture():
    print(json.dumps([m for m in sys.modules if m.startswith('cpp_contracts.shared')]))
    sys.exit(0)
check.implementation_identity = capture
check.verify(None, None, None, None, sys.argv[1], check.ProofTools(*[None] * 4))
""", str(self.output()),
        ], timeout=30)
        self.assertLessEqual({"cpp_contracts.shared.scalar", "cpp_contracts.shared.cpp_adapter",
                              "cpp_contracts.shared.schema"}, set(json.loads(modules)))

    def test_default_scalar_rejects_generator_updated_after_import(self):
        # Both installed identities see the same new file throughout verify().
        # Python still holds the implementation imported before the update.
        original_open = Path.open
        for module in (scalar, cpp_adapter, schema, generate, strategy):
            source = Path(module.__file__)
            updated = self.root / source.name
            updated.write_bytes(source.read_bytes() + b"\n# installed after import\n")

            def open_updated(path, *args, **kwargs):
                return original_open(updated if path == source else path, *args, **kwargs)

            with self.subTest(module=module.__name__), patch.object(Path, "open", open_updated), \
                 patch.object(ScalarStrategy, "generate", side_effect=AssertionError("stale generator invoked")), \
                 self.assertRaisesRegex(VerificationError, source.name):
                self.run_protocol(None, checked_targets=[self.targets["first"]])

    def test_default_scalar_reuses_only_run_boundary_identities(self):
        selection = [self.targets["first"]]
        with patch.object(ScalarStrategy, "generate", side_effect=Unsupported("unit-only refusal")), \
             patch.object(check, "implementation_identity", wraps=check.implementation_identity) as backend, \
             patch.object(check, "strategy_identity", wraps=check.strategy_identity) as strategy:
            report = self.run_protocol(None, checked_targets=selection)
            self.assertEqual((backend.call_count, strategy.call_count), (2, 2))
            backend.reset_mock()
            strategy.reset_mock()
            fresh = self.run_protocol(ScalarStrategy(), checked_targets=selection)
            self.assertEqual((backend.call_count, strategy.call_count), (5, 5))
        self.assertEqual(report, fresh)
        first, second, _ = [row["binding"] for row in report["profiles"][0]["functions"]]
        first["backend"]["files"].clear()
        first["strategy"]["implementation_source"].clear()
        first["strategy"]["implementation"]["files"].clear()
        self.assertEqual(second, fresh["profiles"][0]["functions"][1]["binding"])
        self.assertEqual(report["strategy"], fresh["strategy"])

    def test_default_scalar_rejects_final_identity_drift(self):
        for name, initial in (("implementation_identity", check.implementation_identity()),
                              ("strategy_identity", check.strategy_identity(ScalarStrategy()))):
            with self.subTest(name=name), \
                 patch.object(check, name, side_effect=[initial, {**initial, "changed": True}]), \
                 patch.object(ScalarStrategy, "generate", side_effect=Unsupported("unit-only refusal")), \
                 self.assertRaisesRegex(VerificationError, "changed during verification"):
                self.run_protocol(None)

    def test_default_scalar_rejects_transient_semantics_change_before_checking(self):
        # Only the generator sees the change. Both installed identity reads see the original.
        original = scalar.SCALAR_ANTT_PATH.read_bytes()
        changed = self.root / "changed.antt"
        newlines = original.replace(b"\r\n", b"\n") if b"\r\n" in original else original.replace(b"\n", b"\r\n")
        for data in (original + b"\n-- changed during generation\n", newlines):
            changed.write_bytes(data)
            with patch.object(scalar, "SCALAR_ANTT_PATH", changed), \
                 self.assertRaisesRegex(VerificationError, "Scalar.antt"):
                self.run_protocol(None, checked_targets=[self.targets["first"]])

    def test_default_scalar_requires_validation_for_each_generated_project(self):
        generate = ScalarStrategy.generate
        validations = iter((True, False))

        def skip_second_validation(*args, validate_scalar):
            if not next(validations):
                validate_scalar = None
            return generate(*args, validate_scalar=validate_scalar)

        def checked_inputs(project, *, manifest, proof_scope):
            return {"outcome": "unproved", "checks": {}, "generated_inputs": check.snapshot(project)}

        with patch.object(check, "source_inputs", return_value=self.fresh), \
             patch.object(ProofTools, "identity", return_value={"backend": {"unit_only": True}}), \
             patch.object(ProofTools, "check", side_effect=checked_inputs), \
             patch.object(ScalarStrategy, "generate", side_effect=skip_second_validation), \
             self.assertRaisesRegex(VerificationError, "generated Scalar.antt"):
            verify(*self.inputs, self.output(), self.tools, **self.options)

    def test_default_scalar_rejects_different_checker_inputs(self):
        def changed_inputs(project, *, manifest, proof_scope):
            (project / "specification/src/Scalar.antt").write_text("-- changed before checking\n")
            return {"outcome": "unproved", "checks": {}, "generated_inputs": check.snapshot(project)}

        output = self.output()
        with patch.object(check, "source_inputs", return_value=self.fresh), \
             patch.object(ProofTools, "identity", return_value={"backend": {"unit_only": True}}), \
             patch.object(ProofTools, "check", side_effect=changed_inputs), \
             self.assertRaisesRegex(VerificationError, "inputs changed before proof checking"):
            verify(*self.inputs, output, self.tools, checked_targets=[self.targets["first"]], **self.options)
        self.assertFalse((output / "report.json").exists())

    def test_backend_snapshot_without_a_strategy_matches_fresh_provenance(self):
        ir, contracts, joined = self.fresh
        profile = ir["profiles"][0]
        function = profile["functions"][0]
        args = ir, profile, function, joined[profile["id"], function["id"]], contracts, {}
        snapshot = check.implementation_identity()
        with patch.object(check, "implementation_identity", wraps=check.implementation_identity) as backend:
            binding = check.provenance(*args, backend_snapshot=snapshot)
            backend.assert_not_called()
            self.assertEqual(binding, check.provenance(*args))
            backend.assert_called_once_with()
        self.assertIsNot(binding["backend"]["files"], snapshot["files"])

    def test_entire_selection_rejected_before_identity_generator_or_tools(self):
        profile, first = self.targets["first"]
        invalid = [((profile, "clang:" + "0" * 64),), (("unknown-profile", first),),
                   (("c++23-debug", first),), (self.targets["pending"],),
                   (self.targets["first"], self.targets["pending"])]
        for selection in invalid:
            strategy = RecordingRefusal()
            with self.subTest(selection=selection), \
                 patch.object(check, "source_inputs", return_value=copy.deepcopy(self.fresh)), \
                 patch.object(ProofTools, "identity", side_effect=AssertionError("invalid selection reached tools")), \
                 self.assertRaises(VerificationError):
                verify(*self.inputs, self.output(), self.tools, strategy=strategy,
                       checked_targets=selection, **self.options)
            self.assertEqual(strategy.calls, [])
        # A real canonical target with a failed closure must not reach generation.
        changed = copy.deepcopy(self.fresh)
        next(f for f in changed[0]["profiles"][0]["functions"] if f["id"] == first)["closure_status"] = "unsupported"
        with patch.object(check, "source_inputs", return_value=changed), \
             patch.object(ProofTools, "identity", side_effect=AssertionError("bad closure reached tools")), \
             self.assertRaisesRegex(VerificationError, "not ready"):
            verify(*self.inputs, self.output(), self.tools, checked_targets=((profile, first),), **self.options)

    def test_caller_mutation_cannot_change_dispatch_or_recorded_selection(self):
        requested = [list(self.targets["first"]), list(self.targets["second"])]
        original = copy.deepcopy(requested)
        def mutate():
            requested[:] = [list(self.targets["pending"])]
        strategy = RecordingRefusal(mutate)
        report = self.run_protocol(strategy, checked_targets=requested)
        self.assertEqual(set(strategy.calls), {tuple(pair) for pair in original})
        self.assertEqual(report["checked_targets"], original)
        self.assertEqual(report["status"], "incomplete")
        rows = {row["target_id"]: row for row in report["profiles"][0]["functions"]}
        pending = rows[self.targets["pending"][1]]
        self.assertEqual((pending["outcome"], pending["reason"], pending["checks"]),
                         ("unproved", "not selected for proof checking", {}))
        self.assertTrue(all(row["binding"]["checked_targets"] == original for row in rows.values()))


class ActualCheckedTargetTests(FreshSourceFixture):
    def test_default_scalar_checks_crlf_installation_with_lf_proof_inputs(self):
        # Redirect both identity readers and generation to the same installed bytes.
        installed = self.root / "Scalar.antt"
        source = scalar.SCALAR_ANTT_PATH.read_text(encoding="utf-8")
        installed.write_bytes(source.replace("\n", "\r\n").encode())
        original_open = Path.open

        def open_installed(path, *args, **kwargs):
            return original_open(installed if path == scalar.SCALAR_ANTT_PATH else path, *args, **kwargs)

        output = self.output()
        with patch.object(Path, "open", open_installed):
            report = assess_source_contracts(*self.inputs, output, self.tools,
                                             checked_targets=[self.targets["first"]], **self.options)
        row = next(row for row in report["profiles"][0]["functions"] if "manifest" in row)
        self.assertEqual(row["checks"]["source_contract"]["status"], "checked", row)
        self.assertEqual(row["checks"]["source_contract_kernel"]["status"], "checked", row)
        self.assertEqual(row["binding"]["backend"]["files"]["verification/Scalar.antt"], check.file_hash(installed))
        self.assertEqual(row["binding"]["strategy"]["implementation"]["files"]["Scalar.antt"], check.file_hash(installed))
        project = output / row["binding"]["fingerprint"]
        for name in ("specs/Scalar.antt", "specification/src/Scalar.antt"):
            self.assertEqual((project / name).read_bytes(), source.encode())

    def test_real_component_checks_only_selected_target_and_retains_all_inputs(self):
        output = self.output()
        selection = [self.targets["first"]]
        with patch.object(check, "source_inputs", wraps=check.source_inputs) as captures:
            report = assess_source_contracts(*self.inputs, output, self.tools,
                                             checked_targets=selection, **self.options)
        self.assertEqual(captures.call_count, 2)
        self.assertTrue(all("checked_targets" not in call.kwargs for call in captures.call_args_list))
        self.assertEqual(report["status"], "unproved")
        rows = report["profiles"][0]["functions"]
        self.assertEqual(len(rows), 3)
        selected = next(row for row in rows if row["target_id"] == selection[0][1])
        self.assertEqual(selected["checks"]["source_contract"]["status"], "checked", selected)
        self.assertEqual(selected["checks"]["source_contract_kernel"]["status"], "checked", selected)
        self.assertEqual(selected["checks"]["ir_to_rattle_mir"]["status"], "unproved")
        for row in rows:
            if row is not selected:
                self.assertEqual((row["outcome"], row["reason"], row["checks"]),
                                 ("unproved", "not selected for proof checking", {}))
        ir, contracts = [json.loads((output / name).read_text()) for name in ("input-ir.json", "input-contracts.json")]
        self.assertEqual(len(ir["profiles"][0]["functions"]), 3)
        self.assertEqual(len(contracts["contracts"]), 3)
        self.assertEqual(ir, self.fresh[0])
        self.assertEqual(contracts, self.fresh[1])

    def test_final_unselected_source_mutation_prevents_a_report(self):
        original = self.source.read_bytes()
        output = self.output()
        def mutate():
            self.source.write_bytes(original.replace(b"return n + 1u", b"return n + 2u"))
        strategy = RecordingRefusal(mutate)
        try:
            with self.assertRaisesRegex(VerificationError, "contract lint failed.*stale"):
                verify(*self.inputs, output, self.tools, strategy=strategy,
                       checked_targets=(self.targets["first"],), **self.options)
            self.assertEqual(strategy.calls, [self.targets["first"]])
            self.assertFalse((output / "report.json").exists())
        finally:
            self.source.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
