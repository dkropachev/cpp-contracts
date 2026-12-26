"""Installed source-stage protocol tests; no C++ or proof checker is run."""
from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.preservation.source_stage import LiteralStateSourceStrategy
from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
from cpp_contracts.preservation.state_operand import install
from cpp_contracts.verification.check import ProofTools, snapshot
from cpp_contracts.verification.generate import Unsupported
from cpp_contracts.verification.strategy import GeneratedProject


class LiteralStateSourceStageTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.strategy = LiteralStateSourceStrategy(*(self.root / str(i) for i in range(4)))
        self.project = self.root / "generated"
        for directory in ("src", "specs", "proofs", "antt/src", "specification/src"):
            (self.project / directory).mkdir(parents=True)
        # Synthetic transport inputs exercise dependency enumeration only.
        # They never represent actual source, semantic models or proof evidence.
        for name in ("src/main.rt", "proofs/Lib.antt", "antt/src/Lib.antt", "specification/src/Lib.antt",
                     "specs/Lib.antt", "specs/Lifetime.antt", "BUILD.bazel", "MODULE.bazel"):
            (self.project / name).write_text("-- unit transport bytes\n")
        (self.project / "antt/antt-project.json").write_text(json.dumps({"mounts": {}}))
        install(self.project, "/unit/antt", cells=12)
        self.manifest = GeneratedProject(1, self.strategy.semantics, "unit-only",
            tuple(snapshot(self.project, proof_scope="source-contracts")),
            ("obligations.source_contract", "obligations.ast_to_ir_context_0",
             "obligations.ast_to_mir_operand_context_0", "obligations.ir_to_mir_operand",
             "obligations.ir_to_mir_operand_tail", "cpp_contracts_checked.source_form",
             "cpp_contracts_checked.source_zero_tail"))
        self.args = ({"full": "ir"}, "profile", "target", {"typed": "contract"},
                     {"all": "contracts"}, self.project, Path("/unit/rattle"), Path("/unit/antt"))

    def test_full_generator_receives_whole_inputs_unchanged_and_no_checker_runs(self):
        with patch.object(StateCorrespondenceStrategy, "generate", return_value=self.manifest) as full, \
             patch.object(ProofTools, "check", side_effect=AssertionError("generator dispatched proof tools")):
            actual = self.strategy.generate_source_contracts(*self.args)
        full.assert_called_once_with(*self.args)
        self.assertIs(actual, self.manifest)
        self.assertNotIn("outcome", actual.__dict__)

    def test_missing_literal_or_full_store_obligation_is_refused(self):
        for name in ("obligations.ir_to_mir_operand", "obligations.ir_to_mir_operand_tail",
                     "obligations.ast_to_ir_context_0", "obligations.ast_to_mir_operand_context_0",
                     "cpp_contracts_checked.source_form", "cpp_contracts_checked.source_zero_tail"):
            manifest = replace(self.manifest, source_contracts=tuple(item for item in self.manifest.source_contracts if item != name))
            with self.subTest(name=name), patch.object(StateCorrespondenceStrategy, "generate", return_value=manifest):
                with self.assertRaisesRegex(Unsupported, "every literal-state and full-store"):
                    self.strategy.generate_source_contracts(*self.args)

    def test_multi_context_literal_obligation_parity_is_required(self):
        unmatched = replace(self.manifest, source_contracts=(*self.manifest.source_contracts,
                                                             "obligations.ast_to_ir_context_1"))
        with patch.object(StateCorrespondenceStrategy, "generate", return_value=unmatched):
            with self.assertRaisesRegex(Unsupported, "every literal-state and full-store"):
                self.strategy.generate_source_contracts(*self.args)
        matched = replace(self.manifest, source_contracts=(*self.manifest.source_contracts,
                                                           "obligations.ast_to_ir_context_1",
                                                           "obligations.ast_to_mir_operand_context_1"))
        with patch.object(StateCorrespondenceStrategy, "generate", return_value=matched):
            self.assertIs(self.strategy.generate_source_contracts(*self.args), matched)

    def test_dropped_import_dependency_or_extra_read_input_is_refused(self):
        imported = next(name for name in self.manifest.files if name.endswith("src/checked/specs/Lifetime.antt"))
        missing = replace(self.manifest, files=tuple(name for name in self.manifest.files if name != imported))
        with patch.object(StateCorrespondenceStrategy, "generate", return_value=missing):
            with self.assertRaisesRegex(Unsupported, "enumerate all"):
                self.strategy.generate_source_contracts(*self.args)
        (self.project / "specification/src/unlisted.antt").write_text("-- unlisted imported dependency\n")
        with patch.object(StateCorrespondenceStrategy, "generate", return_value=self.manifest):
            with self.assertRaisesRegex(Unsupported, "enumerate all"):
                self.strategy.generate_source_contracts(*self.args)

    def test_installed_identity_distinguishes_explicit_source_stage(self):
        ordinary = StateCorrespondenceStrategy(*self.strategy.inputs)
        self.assertNotEqual(self.strategy.identity()["fingerprint"], ordinary.identity()["fingerprint"])
        self.assertEqual(self.strategy.identity()["source_stage"], "full-generation-source-checks-v1")
