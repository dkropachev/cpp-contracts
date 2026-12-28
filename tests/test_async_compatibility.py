"""Host-only compatibility with the accepted source and strategy interfaces.

These checks never parse C++, run a compiler, or invoke a proof checker.
"""
import importlib
import itertools
from pathlib import Path
import subprocess
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import cpp_contracts.asynchronous as asynchronous
from cpp_contracts.asynchronous.evidence import FrameEvidence
from cpp_contracts.asynchronous.language import component_adapter
from cpp_contracts.asynchronous.proofs import AsyncProofStrategy
from cpp_contracts.cli import verification_strategy
from cpp_contracts.ir import IRError, current_implementation
from cpp_contracts.lifetime.components import proof_clauses
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported


TARGET = "clang:" + "a" * 64


class AcceptedInterfaceTests(unittest.TestCase):
    def setUp(self):
        # Accidental tool dispatch makes this HOST-only suite fail immediately.
        self.addCleanup(patch.stopall)
        patch.object(subprocess, "Popen", side_effect=AssertionError("host test dispatched a tool")).start()

    def test_every_installed_async_module_imports_without_tool_dispatch(self):
        directory = Path(asynchronous.__file__).parent
        for path in sorted(directory.glob("*.py")):
            with self.subTest(module=path.stem):
                importlib.import_module("cpp_contracts.asynchronous." + path.stem)

    def test_accepted_cli_constructs_the_installed_strategy(self):
        strategy = verification_strategy(SimpleNamespace(
            strategy="async", expected_outcomes=None, async_factor_target=[TARGET]))
        self.assertIs(type(strategy), AsyncProofStrategy)
        self.assertEqual(strategy.factor_targets, (TARGET,))
        self.assertIsNone(strategy.adapter)
        self.assertIsNone(strategy.source_evidence)
        for targets in ([TARGET, TARGET], [""], "not-a-target-list"):
            with self.subTest(targets=targets), self.assertRaises(ValueError):
                AsyncProofStrategy(factor_targets=targets)

    def test_nonfactored_components_preserve_the_shared_manifest(self):
        manifest = object()
        strategy = AsyncProofStrategy(factor_targets=[TARGET])
        arguments = ({}, "profile", "another-target", {}, {}, Path("unused"), Path("unused"), Path("unused"))
        with patch.object(LifetimeStrategy, "generate_source_contracts", return_value=manifest) as shared:
            self.assertIs(strategy.generate_source_contracts(*arguments), manifest)
        shared.assert_called_once_with(*arguments)

    def test_selected_definition_identity_is_forwarded_to_the_shared_extractor(self):
        sentinel = object()
        with patch("cpp_contracts.ir.current_implementation", return_value=sentinel) as shared:
            self.assertIs(asynchronous.current_implementation(selected_definitions=(TARGET,)), sentinel)
        self.assertEqual(shared.call_args.kwargs["selected_definitions"], (TARGET,))
        extension = shared.call_args.kwargs["extension"]
        self.assertEqual(extension.semantics, asynchronous.extension().semantics)

    def test_default_capture_refuses_a_complete_coroutine_before_ordinary_lowering(self):
        extension = asynchronous.extension()
        lowerer = object.__new__(extension.Lowerer)
        lowerer.clang = object()
        body = object()
        with patch.object(asynchronous, "coroutine_body", return_value=body), patch.object(
                lowerer, "fail", side_effect=IRError("complete coroutine refused")) as refused:
            with self.assertRaisesRegex(IRError, "complete coroutine refused"):
                lowerer.lower(object())
        refused.assert_called_once_with(
            body, "actual coroutine AST requires checked suspension/resumption/frame cleanup semantics")

    def test_frame_adapter_uses_accepted_identity_and_retains_its_evidence_association(self):
        evidence = FrameEvidence()
        adapter = component_adapter(evidence=evidence)
        self.assertIs(adapter.extension.evidence, evidence)
        identity = adapter.implementation_identity()
        evidence.begin_stage("initial")
        evidence.snapshot()
        evidence.begin_stage("final")
        self.assertEqual(adapter.implementation_identity(), identity)
        selected = (TARGET,)
        self.assertEqual(adapter.current_implementation(selected_definitions=selected),
                         current_implementation(extension=adapter.extension, selected_definitions=selected))
        self.assertNotEqual(adapter.current_implementation(selected_definitions=selected),
                            adapter.current_implementation())
        self.assertEqual(set(adapter.algebra_files()), {"Lifetime.antt", "ScalarLifetime.antt"})

    def test_frame_strategy_keeps_the_independent_runtime_and_counterexample_gates(self):
        strategy = AsyncProofStrategy(adapter=component_adapter(), factor_targets=[TARGET])
        with patch("cpp_contracts.lifetime.rattle.generate", side_effect=AssertionError("runtime fallback")):
            with self.assertRaisesRegex(BackendUnsupported, "independent executable traversal"):
                strategy.generate(*([None] * 8))
        with self.assertRaisesRegex(BackendUnsupported, "counterexample observation rule"):
            strategy.generate_counterexample(*([None] * 8))

    def test_factoring_reuses_partial_cases_across_nonadjacent_vectors(self):
        choice = {"kind": "allocation-failure"}
        inputs = [choice, {"kind": "source-parameter", "type": {"bits": 32}}, choice, choice]
        # The last choice controls whether the first is needed.
        program = ("sequence", ("branch", ("input", 3),
                                ("branch", ("input", 0), ("skip",), ("skip",)), ("skip",)),
                   ("branch", ("input", 2), ("skip",), ("skip",)))
        original = ("safety : (p0 p1 p2 p3 : ℕ) → p1 < 4294967296 → eqb ((source p0 p1 p2 p3) 0) 0 ≡ true\n"
                    + proof_clauses("safety", inputs, ["h1"]))
        _, proof, receipt, names = AsyncProofStrategy.factor(
            original, {"inputs": inputs, "program": program}, ("obligations.safety",))
        cases = [f"async_source_case_{i}" for i in range(6)]
        self.assertEqual(names, tuple("cpp_contracts_checked." + name for name in cases))
        self.assertEqual([case["decoder_values"] for case in receipt["cases"]], [
            {"2": 0, "3": 0}, {"0": 0, "2": 0, "3": 1},
            {"2": 1, "3": 0}, {"0": 0, "2": 1, "3": 1},
            {"0": 1, "2": 0, "3": 1}, {"0": 1, "2": 1, "3": 1}])
        self.assertEqual(receipt["coverage"], [
            {"vector": list(vector), "case": cases[index]}
            for vector, index in zip(itertools.product((0, 1), repeat=3), (0, 1, 2, 3, 0, 4, 2, 5))])
        self.assertIn("(async_source_case_2 (suc failure0) p1 (suc failure2) zero h1 (failure_nonzero failure2) refl)", proof)

    def test_factoring_reuses_an_empty_decoder_for_every_vector(self):
        inputs = [{"kind": "allocation-failure"} for _ in range(8)]
        original = ("safety : (p0 p1 p2 p3 p4 p5 p6 p7 : ℕ) → eqb ((source p0 p1 p2 p3 p4 p5 p6 p7) 0) 0 ≡ true\n"
                    + proof_clauses("safety", inputs, []))
        _, _, receipt, names = AsyncProofStrategy.factor(
            original, {"inputs": inputs, "program": ("skip",)}, ("obligations.safety",))
        self.assertEqual(names, ("cpp_contracts_checked.async_source_case_0",))
        self.assertEqual(receipt["cases"][0]["decoder_values"], {})
        self.assertEqual(receipt["coverage"], [
            {"vector": list(vector), "case": "async_source_case_0"}
            for vector in itertools.product((0, 1), repeat=8)])

    def test_async_proof_factoring_enforces_environmental_bounds_and_clause_completeness(self):
        from cpp_contracts.lifetime.algebra import Unsupported as AlgebraUnsupported
        with self.assertRaisesRegex(AlgebraUnsupported, "one through eight"):
            AsyncProofStrategy.factor("", {"inputs": [], "program": ("skip",)}, ("obligations.safety",))
        too_many = {"inputs": [{"kind": "allocation-failure"} for _ in range(9)], "program": ("skip",)}
        with self.assertRaisesRegex(AlgebraUnsupported, "one through eight"):
            AsyncProofStrategy.factor("", too_many, ("obligations.safety",))
        one_choice = {"inputs": [{"kind": "allocation-failure"}], "program": ("skip",)}
        incomplete_clauses = (
            "safety : (p0 : ℕ) → eqb ((source p0) 0) 1 ≡ true\n"
            "safety zero = refl\n"
        )
        with self.assertRaisesRegex(ValueError, "incomplete original natural environmental clauses"):
            AsyncProofStrategy.factor(incomplete_clauses, one_choice, ("obligations.safety",))
        duplicate_clauses = (
            "safety : (p0 : ℕ) → eqb ((source p0) 0) 1 ≡ true\n"
            "safety zero = refl\n"
            "safety zero = refl\n"
        )
        with self.assertRaisesRegex(ValueError, "duplicate environmental proof clause"):
            AsyncProofStrategy.factor(duplicate_clauses, one_choice, ("obligations.safety",))


if __name__ == "__main__":
    unittest.main()
