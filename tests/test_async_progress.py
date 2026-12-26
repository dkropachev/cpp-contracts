"""HOST-only tests for async safety vs. progress/fairness premise separation.

Verifies Issue #11 Deliverable 4 and Acceptance Criterion 4 without dispatching
any external compiler or proof checker.
"""

import copy
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous import (
    ProgressSpecification,
    SchedulingPremise,
    inspect_entry,
    progress_report,
    validate_safety_progress_separation,
)
from cpp_contracts.asynchronous.progress import PREMISE_CATEGORIES, PROGRESS_OBLIGATIONS
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


def _canonical_id(seed):
    return "clang:" + digest({"seed": seed})


def _synthetic_analysis(functions, *, coroutine_evidence=()):
    ir = {
        "source_revision": "0" * 40,
        "profiles": [{"id": "c++23-debug", "status": "extracted", "functions": functions}],
    }
    artifact = {
        "kind": "async-source-development",
        "schema_version": 1,
        "proof_status": "unproved",
        "ir": ir,
        "coroutine_evidence": list(coroutine_evidence),
    }
    artifact["fingerprint"] = digest(artifact)
    return artifact


class AsyncProgressSeparationTests(unittest.TestCase):
    def setUp(self):
        self.addCleanup(patch.stopall)
        patch.object(subprocess, "Popen", side_effect=AssertionError("host test dispatched a tool")).start()

    def test_premise_and_specification_validation(self):
        fair = SchedulingPremise("fairness", "scheduler runs every runnable shard queue fairly")
        delivery = SchedulingPremise("message_delivery", "queued cross-shard messages are delivered")
        spec = ProgressSpecification(obligation="eventual-completion", premises=(fair, delivery))
        self.assertEqual(spec.covered_categories, ("fairness", "message_delivery"))
        self.assertEqual(spec.missing_categories, ("cancellation_policy", "producer_completion"))
        serialized = spec.to_dict()
        self.assertEqual(serialized["obligation"], "eventual-completion")
        self.assertEqual(len(serialized["fingerprint"]), 64)

        with self.assertRaises(IRError):
            SchedulingPremise("unknown-category", "valid text")
        with self.assertRaises(IRError):
            SchedulingPremise("fairness", "   ")
        with self.assertRaises(IRError):
            SchedulingPremise("fairness", "valid", scope="")
        with self.assertRaises(IRError):
            ProgressSpecification(obligation="not-an-obligation")
        with self.assertRaises(IRError):
            ProgressSpecification(premises=(fair, fair))
        with self.assertRaises(IRError):
            ProgressSpecification(premises=[fair])

    def test_proved_safety_never_infers_eventual_completion(self):
        all_premises = tuple(
            SchedulingPremise(cat, f"explicit {cat} premise")
            for cat in sorted(PREMISE_CATEGORIES)
        )
        spec = ProgressSpecification(obligation="eventual-completion", premises=all_premises)
        for safety_status in ("proved", "conditional", "unproved", "violated"):
            with self.subTest(safety_status=safety_status):
                prog = progress_report(safety_status, progress_spec=spec)
                self.assertEqual(prog["status"], "unproved")
                self.assertFalse(prog["checked"])
                self.assertFalse(prog["discharged_by_safety"])
                self.assertFalse(prog["inferred_from_safety"])
                self.assertFalse(prog["safety_upgraded_by_progress_assumptions"])
                self.assertEqual(prog["missing_premise_categories"], [])
                report = {
                    "safety": {"status": safety_status, "external_assumptions": [], "dependencies": []},
                    "progress": prog,
                }
                self.assertIs(validate_safety_progress_separation(report), report)

    def test_checked_progress_requires_all_premises_and_both_kernel_evidence(self):
        complete_premises = tuple(
            SchedulingPremise(cat, f"explicit {cat} premise")
            for cat in sorted(PREMISE_CATEGORIES)
        )
        complete_spec = ProgressSpecification(premises=complete_premises)
        partial_spec = ProgressSpecification(premises=complete_premises[:2])
        valid_evidence = {
            "kind": "checked-progress-proof",
            "kernels": ["both"],
            "axioms": "none",
            "fingerprint": "a" * 64,
        }

        with self.assertRaisesRegex(IRError, "safety is not proved"):
            progress_report("unproved", progress_spec=complete_spec, checked=True, proof_evidence=valid_evidence)
        with self.assertRaisesRegex(IRError, "missing"):
            progress_report("proved", progress_spec=partial_spec, checked=True, proof_evidence=valid_evidence)
        with self.assertRaisesRegex(IRError, "both-kernel axiom-free"):
            progress_report("proved", progress_spec=complete_spec, checked=True, proof_evidence=None)
        with self.assertRaisesRegex(IRError, "both-kernel axiom-free"):
            progress_report(
                "proved",
                progress_spec=complete_spec,
                checked=True,
                proof_evidence={**valid_evidence, "axioms": "scheduler_axiom"},
            )
        with self.assertRaisesRegex(IRError, "unchecked progress cannot carry"):
            progress_report("proved", progress_spec=complete_spec, checked=False, proof_evidence=valid_evidence)

        checked = progress_report("proved", progress_spec=complete_spec, checked=True, proof_evidence=valid_evidence)
        self.assertEqual(checked["status"], "conditional")
        self.assertTrue(checked["checked"])
        self.assertFalse(checked["inferred_from_safety"])

    def test_validator_rejects_conflated_safety_and_progress_reports(self):
        base = {
            "safety": {
                "status": "unproved",
                "external_assumptions": ["standard-scalar-allocation-v1"],
                "dependencies": [{"target": _canonical_id("callee"), "kind": "internal", "status": "unproved", "used_as_axiom": False}],
            },
            "progress": progress_report(
                "unproved",
                scheduling_assumptions=["scheduler eventually dispatches queued messages"],
            ),
        }
        validate_safety_progress_separation(base)

        # Discharging progress from safety alone
        discharged = copy.deepcopy(base)
        discharged["progress"]["discharged_by_safety"] = True
        with self.assertRaisesRegex(IRError, "discharged_by_safety=False"):
            validate_safety_progress_separation(discharged)

        # Inferring eventual completion from safety alone
        inferred = copy.deepcopy(base)
        inferred["progress"]["inferred_from_safety"] = True
        with self.assertRaisesRegex(IRError, "inferred_from_safety=False"):
            validate_safety_progress_separation(inferred)

        # Proved progress without checked proof evidence
        forged_progress = copy.deepcopy(base)
        forged_progress["progress"]["status"] = "proved"
        with self.assertRaisesRegex(IRError, "without checked progress evidence"):
            validate_safety_progress_separation(forged_progress)

        # Progress assumptions upgrading safety
        upgraded = copy.deepcopy(base)
        upgraded["progress"]["safety_upgraded_by_progress_assumptions"] = True
        with self.assertRaisesRegex(IRError, "cannot upgrade safety"):
            validate_safety_progress_separation(upgraded)

        # Scheduling premise leaked into safety external_assumptions
        leaked = copy.deepcopy(base)
        leaked["safety"]["external_assumptions"].append("scheduler eventually dispatches queued messages")
        with self.assertRaisesRegex(IRError, "cannot appear as safety external assumptions"):
            validate_safety_progress_separation(leaked)

        # Axiom dependency rejected
        axiom = copy.deepcopy(base)
        axiom["safety"]["dependencies"][0]["used_as_axiom"] = True
        with self.assertRaisesRegex(IRError, "cannot be used as an axiom"):
            validate_safety_progress_separation(axiom)

        # Incomplete dependency cannot yield proved safety
        incomplete_proved = copy.deepcopy(base)
        incomplete_proved["safety"]["status"] = "proved"
        incomplete_proved["safety"]["dependencies"][0]["status"] = "incomplete"
        with self.assertRaisesRegex(IRError, "cannot yield proved safety"):
            validate_safety_progress_separation(incomplete_proved)

        # Incomplete/unsupported safety must propagate to progress
        mismatched_prop = copy.deepcopy(base)
        mismatched_prop["safety"]["status"] = "incomplete"
        mismatched_prop["progress"]["status"] = "unproved"
        with self.assertRaisesRegex(IRError, "must propagate to progress status"):
            validate_safety_progress_separation(mismatched_prop)

    def test_inspect_entry_separates_safety_and_structured_progress_premises(self):
        fn_id = _canonical_id("never_dispatched")
        analysis = _synthetic_analysis([{
            "id": fn_id,
            "extraction_status": "extracted",
            "closure_status": "extracted",
            "ir_fingerprint": "b" * 64,
            "obligations": ["memory-safety", "cleanup"],
            "assumptions": ["standard-scalar-allocation-v1"],
            "dependencies": [],
        }])
        spec = ProgressSpecification(
            obligation="continuation-dispatch",
            premises=(
                SchedulingPremise("fairness", "destination shard polls its message queue"),
                SchedulingPremise("message_delivery", "enqueued slot is delivered once"),
            ),
        )
        with patch("cpp_contracts.asynchronous.validate", return_value=analysis):
            report = inspect_entry(
                analysis,
                "c++23-debug",
                fn_id,
                progress_assumptions=["producer terminates before shutdown"],
                progress_spec=spec,
            )
        self.assertEqual(report["safety"]["status"], "unproved")
        self.assertEqual(report["safety"]["external_assumptions"], ["standard-scalar-allocation-v1"])
        self.assertEqual(report["progress"]["status"], "unproved")
        self.assertEqual(report["progress"]["obligation"], "continuation-dispatch")
        self.assertFalse(report["progress"]["checked"])
        self.assertFalse(report["progress"]["inferred_from_safety"])
        self.assertEqual(
            report["progress"]["covered_premise_categories"],
            ["fairness", "message_delivery"],
        )
        self.assertEqual(
            report["progress"]["missing_premise_categories"],
            ["cancellation_policy", "producer_completion"],
        )
        self.assertIn("producer terminates before shutdown", report["progress"]["scheduling_assumptions"])
        self.assertIn("destination shard polls its message queue", report["progress"]["scheduling_assumptions"])

        # String instead of sequence, empty, and duplicate assumptions rejected
        with patch("cpp_contracts.asynchronous.validate", return_value=analysis):
            for bad in ("single string", [""], ["dup", "dup"]):
                with self.subTest(bad=bad), self.assertRaises(IRError):
                    inspect_entry(analysis, "c++23-debug", fn_id, progress_assumptions=bad)


if __name__ == "__main__":
    unittest.main()
