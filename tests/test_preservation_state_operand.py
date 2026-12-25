"""Literal import and goal generation only; no source/MIR proof is dispatched."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.preservation.generate import Unsupported
from cpp_contracts.preservation.state_operand import install, source_equalities, require_current_literal_operand_inputs
from cpp_contracts.verification.check import VerificationError, snapshot


class LiteralStateOperandTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / "specs/nested").mkdir(parents=True)
        # These are transport test bytes, never a C++ counterpart or proof.
        self.modules = {"Lib.antt": b"pub mod Lifetime\r\n-- literal namespace Rattle.checked.specs\n",
                        "Lifetime.antt": Path(__file__).parents[1].joinpath("cpp_contracts/lifetime/Lifetime.antt").read_bytes(),
                        "nested/Lib.antt": "-- original unicode ℕ\n".encode()}
        for name, value in self.modules.items():
            (self.root / "specs" / name).write_bytes(value)
        (self.root / "antt").mkdir()
        self.config = {"name": "obligations", "mounts": {"cpp_contracts_checked": "../specification"},
                       "native-extensions": ["nat"]}
        (self.root / "antt/antt-project.json").write_text(json.dumps(self.config))

    def test_original_namespace_modules_and_all_input_bytes_are_retained(self):
        files = install(self.root, "/tool/antt", cells=64)
        copied = self.root / "specification/inputs/literal-mir/Rattle/src/checked/specs"
        for name, value in self.modules.items():
            self.assertEqual((copied / name).read_bytes(), value)
            self.assertEqual((self.root / "specs" / name).read_bytes(), value)
        self.assertTrue(require_current_literal_operand_inputs(self.root))
        self.assertEqual(len(files), len(self.modules) + 4)  # wrappers, project, provenance
        changed = json.loads((self.root / "antt/antt-project.json").read_text())
        self.assertEqual(changed["mounts"]["cpp_contracts_checked"], "../specification")
        self.assertEqual(changed["native-extensions"], self.config["native-extensions"])

    def test_mutation_addition_and_changed_mount_are_stale(self):
        install(self.root, "/tool/antt", cells=64)
        for relative in ("specs/Lib.antt", "specification/inputs/literal-mir/Rattle/src/checked/specs/Lib.antt",
                         "specification/inputs/literal-mir/Rattle/src/Lib.antt"):
            path = self.root / relative
            original = path.read_bytes()
            path.write_bytes(original + b"\n-- changed")
            with self.subTest(path=relative), self.assertRaises(VerificationError):
                require_current_literal_operand_inputs(self.root)
            path.write_bytes(original)
        extra = self.root / "specs/extra.antt"
        extra.write_text("-- extra")
        with self.assertRaises(VerificationError): require_current_literal_operand_inputs(self.root)
        extra.unlink()
        config = json.loads((self.root / "antt/antt-project.json").read_text())
        config["mounts"]["Rattle"] = "elsewhere"
        (self.root / "antt/antt-project.json").write_text(json.dumps(config))
        with self.assertRaises(VerificationError): require_current_literal_operand_inputs(self.root)

    def test_existing_mount_and_indirect_modules_are_refused(self):
        self.config["mounts"]["Rattle"] = "existing"
        (self.root / "antt/antt-project.json").write_text(json.dumps(self.config))
        with self.assertRaises(Unsupported): install(self.root, "/tool/antt", cells=64)
        del self.config["mounts"]["Rattle"]
        (self.root / "antt/antt-project.json").write_text(json.dumps(self.config))
        path = self.root / "specs/nested/Lib.antt"
        path.unlink(); path.symlink_to(self.root / "specs/Lib.antt")
        with self.assertRaises(Unsupported): install(self.root, "/tool/antt", cells=64)

    def test_tampered_metadata_wrapper_or_layout_is_refused(self):
        install(self.root, "/tool/antt", cells=64)
        meta_path = self.root / "specification/inputs/literal-mir-operand.json"
        original_meta = meta_path.read_text()
        layout = self.root / "specification/inputs/executable-layout.json"
        layout.write_text(json.dumps({"cells": 64}))
        self.assertTrue(require_current_literal_operand_inputs(self.root))
        layout.write_text(json.dumps({"cells": 63}))
        with self.assertRaisesRegex(VerificationError, "executable layout"):
            require_current_literal_operand_inputs(self.root)
        layout.unlink()

        # Rewriting both the imported copy and metadata cannot smuggle altered
        # bytes or modified wrapper definitions past freshness validation.
        copied_lib = self.root / "specification/inputs/literal-mir/Rattle/src/checked/specs/Lib.antt"
        original_copied = copied_lib.read_bytes()
        copied_lib.write_bytes(original_copied + b"-- rewritten\n")
        meta = json.loads(original_meta)
        from cpp_contracts.verification.check import file_hash
        key = "specification/inputs/literal-mir/Rattle/src/checked/specs/Lib.antt"
        meta["package_inputs"][key] = file_hash(copied_lib)
        meta["imported_modules"][key] = file_hash(copied_lib)
        meta_path.write_text(json.dumps(meta))
        with self.assertRaisesRegex(VerificationError, "differ from original"):
            require_current_literal_operand_inputs(self.root)
        copied_lib.write_bytes(original_copied)
        meta_path.write_text(original_meta)

        wrapper = self.root / "specification/inputs/literal-mir/Rattle/src/Lib.antt"
        original_wrapper = wrapper.read_text()
        wrapper.write_text("pub mod checked\n-- extra definition\n")
        meta = json.loads(original_meta)
        meta["package_inputs"]["specification/inputs/literal-mir/Rattle/src/Lib.antt"] = file_hash(wrapper)
        meta_path.write_text(json.dumps(meta))
        with self.assertRaisesRegex(VerificationError, "wrapper module changed"):
            require_current_literal_operand_inputs(self.root)
        wrapper.write_text(original_wrapper)
        meta_path.write_text(original_meta)

        # Indirect metadata via symlink is rejected.
        outside = self.root / "outside-meta.json"
        outside.write_text(original_meta)
        meta_path.unlink()
        meta_path.symlink_to(outside)
        with self.assertRaisesRegex(VerificationError, "indirect"):
            require_current_literal_operand_inputs(self.root)

    def test_universal_selector_and_tail_keep_all_environmental_nats(self):
        inputs = [{"kind": "source-parameter", "type": {"bits": 32}},
                  {"kind": "exception-storage-failure", "type": {"kind": "bool"}}]
        text, names = source_equalities(inputs, 64)
        self.assertIn("(p0 : ℕ) → (p1 : ℕ) → (cell_index : ℕ) → p0 < 4294967296", text)
        self.assertIn("source p0 p1 cell_index ≡ actual_mir_source p0 p1 cell_index", text)
        self.assertIn("(rest : ℕ) → p0 < 4294967296", text)
        self.assertIn("ir_to_mir_operand p0 p1 (64 + rest) h0", text)
        self.assertNotIn("p1 <", text)
        self.assertNotIn("cell_index <", text)
        self.assertEqual(names, ("obligations.ir_to_mir_operand", "obligations.ir_to_mir_operand_tail"))


RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))


@unittest.skipUnless(RATTLE.is_dir(), "requires installed fixture parser and pinned generator environment")
class LiteralStateProductionGeneratorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from test_lifetime_components import prepare_source
        from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
        from cpp_contracts.lifetime.evidence import LifetimeEvidence
        from cpp_contracts.verification.check import source_inputs
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve()
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory(); cls.addClassCleanup(temporary.cleanup)
            cls.directory = Path(temporary.name)
        cls.inputs, cls.options = prepare_source(cls.directory / "source", fixtures=Path(__file__).parent / "fixtures/preservation")
        cls.evidence = LifetimeEvidence()
        cls.strategy = StateCorrespondenceStrategy(*cls.inputs, source_evidence=cls.evidence, **cls.options)
        cls.ir, cls.contracts, cls.joined = source_inputs(*cls.inputs, extension=cls.strategy.extension,
            source_evidence=cls.evidence, evidence_directory=cls.directory / "source-evidence", **cls.options)
        function = next(f for f in cls.ir["profiles"][0]["functions"] if f["qualified_name"] == "preservation::wrap")
        cls.function = function
        cls.args = cls.ir, "c++23-dev", function["id"], cls.joined["c++23-dev", function["id"]], cls.contracts

    def test_production_full_generation_retains_both_operands_and_manifest(self):
        from cpp_contracts.verification.strategy import validate_manifest, verification_input_fingerprint
        project = self.directory / "full"
        manifest = self.strategy.generate(*self.args, project, RATTLE, RATTLE.parent / "antt")
        validate_manifest(manifest, semantics=self.ir["semantics"],
                          input_fingerprint=verification_input_fingerprint(*self.args), project=project)
        self.assertEqual(set(manifest.files), set(snapshot(project)))
        self.assertTrue(require_current_literal_operand_inputs(project))
        for name in ("obligations.ast_to_ir_context_0", "obligations.ast_to_mir_operand_context_0",
                     "obligations.ir_to_mir_operand", "obligations.ir_to_mir_operand_tail",
                     "cpp_contracts_checked.source_form", "cpp_contracts_checked.source_zero_tail"):
            self.assertIn(name, manifest.source_contracts)
        metadata = json.loads((project / "specification/inputs/ast-context-0.json").read_text())
        self.assertEqual(metadata["literal_mir_operand"], "Rattle.checked.specs.source")
        obligations = (project / "antt/src/Lib.antt").read_text()
        self.assertIn("from Rattle.checked.specs use source as actual_mir_source", obligations)
        # The contract-observable retained root value is compared unconditionally.
        pair = next(pair for pair in metadata["object_relation"] if pair["kind"] == "parameter")
        self.assertIn("eqb ((ast_result_0 p0) " + str(pair["ast"]) + ") ((actual_mir_source p0) " + str(pair["ir"]) + ")", obligations)
        self.assertFalse((project / "result.json").exists())
        self.assertFalse((project / "proof-cache").exists())

    def test_component_generation_does_not_invent_a_mir_operand(self):
        project = self.directory / "component"
        manifest = self.strategy.generate_source_contracts(*self.args, project, RATTLE, RATTLE.parent / "antt")
        self.assertNotIn("obligations.ir_to_mir_operand", manifest.source_contracts)
        self.assertNotIn("Rattle", json.loads((project / "antt/antt-project.json").read_text())["mounts"])
        self.assertFalse((project / "specification/inputs/literal-mir-operand.json").exists())

    def test_full_bridge_refuses_a_reifier_substitution(self):
        from cpp_contracts.lifetime.algebra import Reify
        from cpp_contracts.verification.generate import Unsupported as BackendUnsupported
        class DifferentReifier(Reify):
            pass
        def substituted(ir, profile_id, function_id, contract, contracts):
            actual = self.strategy._base_target(ir, profile_id, function_id, contracts)
            # Even byte-identical output from a substitute class cannot pass
            # the full emitter's exact installed-base boundary.
            actual.__class__ = DifferentReifier
            return actual
        project = self.directory / "different-reifier"
        with patch.object(self.strategy, "target_model", side_effect=substituted):
            with self.assertRaisesRegex(BackendUnsupported, "actual base Code reifier"):
                self.strategy.generate(*self.args, project, RATTLE, RATTLE.parent / "antt")
        self.assertFalse((project / "specification/inputs/literal-mir-operand.json").exists())
