"""Evidence transport conformance and actual Clang routing; never proof evidence."""

import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.inventory import inventory
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.extract import Lowerer
from cpp_contracts.ir.schema import validate
from cpp_contracts.verification import ProofTools, ScalarStrategy, assess_source_contracts
from cpp_contracts.verification.check import source_inputs
from cpp_contracts.verification.evidence import (EvidenceError, capture_evidence, stage_reference,
                                                 validate_history)


class UnitCollector:
    """Explicit synthetic protocol fixture, with no native or proof authority."""
    protocol_version = 1

    def __init__(self, fail_stage=None):
        self.rows = []
        self.fail_stage = fail_stage
        self.fail_snapshot = False
        self.mutate_ir = False
        self.return_verdict = False

    def identity(self):
        value = {"unit_only": True, "fail_stage": self.fail_stage,
                 "source": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
        return {**value, "fingerprint": digest(value)}

    def begin_stage(self, name):
        if any(row["name"] == name for row in self.rows):
            raise ValueError("duplicate fixture stage")
        self.rows.append({"name": name, "contexts": []})

    def snapshot(self):
        if self.fail_snapshot:
            raise ValueError("fixture snapshot failed")
        return {"stages": copy.deepcopy(self.rows), "unit_only": True}

    def validate(self, value, ir, *, stage):
        if stage == self.fail_stage:
            raise ValueError("fixture validation refused " + stage)
        if self.mutate_ir:
            ir["changed"] = True
        if self.return_verdict:
            return "proved"
        if not any(row["name"] == stage for row in value["stages"]):
            raise ValueError("missing stage")


def unit_extension(collector):
    class Extension:
        evidence = collector

        @staticmethod
        def implementation_identity():
            value = {"evidence": collector.identity()}
            return {**value, "fingerprint": digest(value)}
    return Extension


class EvidenceConformanceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def stage(self, collector, name):
        return capture_evidence(collector, unit_extension(collector), name, self.root / name)

    def test_selected_extension_collector_cannot_silently_disable_retention(self):
        with self.assertRaisesRegex(EvidenceError, "explicit source_evidence retention"):
            with capture_evidence(None, unit_extension(UnitCollector()), "capture", None):
                self.fail("unretained extension reached extraction")

    def test_failed_validator_retains_snapshot_before_error(self):
        collector = UnitCollector(fail_stage="initial")
        with self.assertRaisesRegex(ValueError, "refused initial"):
            with self.stage(collector, "initial") as stage:
                stage.ir = {"profiles": []}
        receipt = json.loads((self.root / "initial/receipt.json").read_text())
        self.assertEqual(receipt["status"], "failed")
        self.assertTrue((self.root / "initial/snapshot.json").is_file())
        self.assertEqual(receipt["proof_status"], "unproved")

    def test_original_error_survives_failed_snapshot(self):
        collector = UnitCollector()
        with self.assertRaisesRegex(RuntimeError, "original extraction failed"):
            with self.stage(collector, "initial"):
                collector.fail_snapshot = True
                raise RuntimeError("original extraction failed")
        receipt = json.loads((self.root / "initial/receipt.json").read_text())
        self.assertIn("original extraction failed", receipt["source_error"]["message"])
        self.assertIn("snapshot failed", receipt["validation_error"]["message"])
        self.assertIsNone(receipt["raw_snapshot"])

    def test_mismatched_selected_extension_is_rejected_and_retained(self):
        collector = UnitCollector()
        with self.assertRaisesRegex(EvidenceError, "exact selected extension"):
            with capture_evidence(collector, unit_extension(UnitCollector()), "initial", self.root / "initial"):
                self.fail("invalid association reached extraction")
        self.assertTrue((self.root / "initial/receipt.json").is_file())

    def test_validator_mutation_or_verdict_is_rejected(self):
        for mode, message in (("mutate_ir", "modified its input"), ("return_verdict", "never a verdict")):
            collector = UnitCollector()
            setattr(collector, mode, True)
            with self.subTest(mode=mode), self.assertRaisesRegex(EvidenceError, message):
                with self.stage(collector, mode) as stage:
                    stage.ir = {"profiles": []}

    def test_identity_change_is_rejected(self):
        collector = UnitCollector()
        with self.assertRaisesRegex(EvidenceError, "configuration changed"):
            with self.stage(collector, "initial") as stage:
                stage.ir = {"profiles": []}
                collector.fail_stage = "different-configuration"

    def test_retained_snapshot_cannot_be_replaced_by_external_symlink(self):
        collector = UnitCollector()
        with self.stage(collector, "initial") as stage:
            stage.ir = {"profiles": []}
        snapshot = self.root / "initial/snapshot.json"
        outside = self.root / "outside.json"
        outside.write_bytes(snapshot.read_bytes())
        snapshot.unlink()
        snapshot.symlink_to(outside)
        with self.assertRaisesRegex(EvidenceError, "regular local file"):
            stage_reference(self.root / "initial")

    def test_initial_history_and_retained_file_mutations_are_rejected(self):
        collector = UnitCollector()
        with self.stage(collector, "initial") as stage:
            stage.ir = {"profiles": []}
        initial = stage_reference(self.root / "initial")
        collector.rows[0]["contexts"].append({"rewritten": True})
        with self.stage(collector, "final") as stage:
            stage.ir = {"profiles": []}
        final = stage_reference(self.root / "final")
        with self.assertRaisesRegex(EvidenceError, "rewrote or omitted"):
            validate_history(initial, final)
        (self.root / "initial/snapshot.json").write_text("{}")
        with self.assertRaisesRegex(EvidenceError, "changed during checking"):
            validate_history(initial, final)


class ActualClangEvidenceTransportTests(unittest.TestCase):
    """Actual extraction with an explicitly synthetic transport-only extension."""
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        source = self.root / "entry.cc"
        source.write_text("unsigned identity(unsigned x) noexcept { return x; }\n")
        database = self.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(self.root), "file": "entry.cc",
                                         "arguments": ["clang++", "-c", "entry.cc"]}]))
        environment = Path(__file__).resolve().parents[1] / "environment"
        self.inputs = self.root, database, environment / "profiles.json", environment / "toolchain.lock.json"
        self.options = {"selected_profiles": ["c++23-dev"]}
        scaffold(inventory(*self.inputs, **self.options))

    def extension(self, collector):
        class ObservingLowerer(Lowerer):
            def lower(self, cursor):
                collector.rows[-1]["contexts"].append(copy.deepcopy(self.source_context))
                return super().lower(cursor)
        extension = unit_extension(collector)
        extension.Lowerer = ObservingLowerer
        extension.semantics = "cpp-contracts.unit-transport.v1"
        extension.schema_version = 1
        extension.validate = staticmethod(lambda report: validate(report, semantics=extension.semantics))
        return extension

    def test_actual_two_fresh_extractions_equal_and_raw_stages_separate(self):
        collector = UnitCollector()
        extension = self.extension(collector)
        first = source_inputs(*self.inputs, extension=extension, source_evidence=collector,
            evidence_stage="initial", evidence_directory=self.root / "evidence/initial", **self.options)
        second = source_inputs(*self.inputs, extension=extension, source_evidence=collector,
            evidence_stage="final", evidence_directory=self.root / "evidence/final", **self.options)
        self.assertEqual(first, second)
        initial, final = [stage_reference(self.root / "evidence" / name) for name in ("initial", "final")]
        self.assertNotEqual(initial["snapshot"]["sha256"], final["snapshot"]["sha256"])
        validate_history(initial, final)
        self.assertTrue(collector.rows[0]["contexts"])
        self.assertEqual(collector.rows[0]["contexts"], collector.rows[1]["contexts"])

    def test_actual_assessor_retains_both_stages_with_pending_targets_unproved(self):
        collector = UnitCollector()
        extension = self.extension(collector)
        strategy = ScalarStrategy()
        strategy.extension = extension
        strategy.semantics = extension.semantics
        tools = ProofTools(Path("/opt/rattle/rattle"), Path(os.environ["ANTT"]),
                           Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]))
        output = self.root / "assessment"
        report = assess_source_contracts(*self.inputs, output, tools, strategy=strategy,
                                        source_evidence=collector, **self.options)
        self.assertEqual(report["status"], "unproved")
        self.assertEqual(set(report["source_evidence"]) - {"manifest", "proof_status"}, {"initial", "final"})
        target, = report["profiles"][0]["functions"]
        self.assertEqual(target["outcome"], "unproved")
        self.assertEqual(target["checks"], {})
        self.assertEqual(target["binding"]["source_evidence"], report["source_evidence"]["initial"])
        self.assertEqual(set(json.loads((output / "source-evidence/manifest.json").read_text())["stages"]),
                         {"initial", "final"})

    def test_assessor_retains_initial_and_final_failures_without_success_report(self):
        # Pending contracts ensure no proof process runs. These are transport and
        # actual-Clang control-flow checks, never proof acceptance fixtures.
        for failed in ("initial", "final"):
            collector = UnitCollector(fail_stage=failed)
            extension = self.extension(collector)
            strategy = ScalarStrategy()
            strategy.extension = extension
            strategy.semantics = extension.semantics
            tools = ProofTools(Path("/opt/rattle/rattle"), Path(os.environ["ANTT"]),
                               Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]))
            output = self.root / failed
            with self.subTest(stage=failed), self.assertRaisesRegex(ValueError, "refused " + failed):
                assess_source_contracts(*self.inputs, output, tools, strategy=strategy,
                                        source_evidence=collector, **self.options)
            self.assertFalse((output / "report.json").exists())
            manifest = json.loads((output / "source-evidence/manifest.json").read_text())
            self.assertIn(failed, manifest["stages"])
            self.assertIn("run_error", manifest)
            self.assertTrue((output / "source-evidence" / failed / "snapshot.json").is_file())
            if failed == "final":
                self.assertEqual(json.loads((output / "source-evidence/initial/receipt.json").read_text())["status"], "validated")


if __name__ == "__main__":
    unittest.main()
