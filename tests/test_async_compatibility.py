"""Host-only compatibility with the accepted source and strategy interfaces.

These checks never parse C++, run a compiler, or invoke a proof checker.
"""
import importlib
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
