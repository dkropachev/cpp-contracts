"""Suite acceptance policy regressions; these are not proof-tool receipts."""

import copy
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.suites import Case, Suite, SuiteError, run_suite
from cpp_contracts.suites.runner import _select


class SuitePolicyTests(unittest.TestCase):
    def setUp(self):
        self.suite = Suite("policy-test", ("cleanup",), (
            Case("cleanup-positive", "canonical-positive", "c++23-dev", ("cleanup",)),
            Case("cleanup-negative", "canonical-negative", "c++23-dev", ("cleanup",), "violated")))
        self.suite.validate()
        def function(identifier, outcome):
            return {"target_id": identifier, "checks": {
                "source_contract": {"status": "checked"},
                "source_contract_kernel": {"status": "checked"},
                "ir_to_rattle_mir": {"status": "checked"}},
                "binding": {"external_assumptions": []}, "annotation_status": "ready",
                "outcome": outcome, "source": {"file": "src/api.cc", "line": 1},
                "counterevidence": {"status": "checked"}}
        # Deliberate synthetic inputs test only the selection policy. Production
        # run_suite never accepts such reports: it always calls the real driver.
        self.verification = {"kind": "checked-verification", "proof_scope": "full",
            "profiles": [{"id": "c++23-dev", "status": "checked", "reason": None,
                          "functions": [function("canonical-positive", "proved"), function("canonical-negative", "violated")]}],
            "trusted_components": ["policy-test-only"], "external_assumptions": []}
        self.ir = {"profiles": [{"id": "c++23-dev", "functions": [
            {"id": identifier, "dependencies": [], "closure_status": "extracted", "obligations": []}
            for identifier in ("canonical-positive", "canonical-negative")]}]}

    def select(self, verification=None, ir=None):
        return _select(self.suite, verification or self.verification, ir or self.ir)

    def test_policy_requires_each_positive_area_and_checked_negative(self):
        for suite in (replace(self.suite, required_areas=("cleanup", "shard-ownership")),
                      replace(self.suite, cases=self.suite.cases[:1]),
                      replace(self.suite, cases=(self.suite.cases[0], self.suite.cases[0])),
                      replace(self.suite, cases=(replace(self.suite.cases[0], expected_outcome="unsupported"), self.suite.cases[1])),
                      replace(self.suite, required_areas=["cleanup"])):
            with self.subTest(suite=suite), self.assertRaises(SuiteError):
                suite.validate()

    def test_assessment_and_missing_mir_cannot_pass(self):
        for change in ("assessment", "mir", "kernel", "pending", "unsupported"):
            report = copy.deepcopy(self.verification)
            positive = report["profiles"][0]["functions"][0]
            if change == "assessment":
                report.update(kind="source-contract-assessment", proof_scope="source-contracts")
            elif change == "mir":
                positive["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
            elif change == "kernel":
                del positive["checks"]["source_contract_kernel"]
            elif change == "pending":
                positive["annotation_status"] = "pending"
            else:
                positive["outcome"] = "unsupported"
            with self.subTest(change=change):
                self.assertEqual(self.select(report)["status"], "incomplete")

    def test_timeout_and_unchecked_witness_are_not_negative_success(self):
        for change in ("unproved", "tool-error", "witness", "mir"):
            report = copy.deepcopy(self.verification)
            negative = report["profiles"][0]["functions"][1]
            if change in {"unproved", "tool-error"}:
                negative["outcome"] = change
            elif change == "witness":
                negative["counterevidence"]["status"] = "unproved"
            else:
                negative["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
            with self.subTest(change=change):
                self.assertEqual(self.select(report)["status"], "incomplete")

    def test_missing_profile_internal_axiom_and_assumption_remain_incomplete(self):
        for change in ("profile", "internal-axiom", "closure", "assumption"):
            report, ir = copy.deepcopy(self.verification), copy.deepcopy(self.ir)
            if change == "profile":
                report["profiles"][0]["id"] = "c++26-dev"
            elif change == "internal-axiom":
                ir["profiles"][0]["functions"][0]["dependencies"] = [{"used_as_axiom": True}]
            elif change == "closure":
                ir["profiles"][0]["functions"][0]["closure_status"] = "incomplete"
            else:
                report["profiles"][0]["functions"][0]["binding"]["external_assumptions"] = ["unchecked"]
            with self.subTest(change=change):
                self.assertEqual(self.select(report, ir)["status"], "incomplete")

    def test_negative_boundary_assumptions_are_explicit_exact_and_still_require_mir(self):
        boundary = ("declared-external-boundary",)
        negative = replace(self.suite.cases[1], external_assumptions=boundary)
        suite = replace(self.suite, cases=(self.suite.cases[0], negative))
        suite.validate()
        report = copy.deepcopy(self.verification)
        report["external_assumptions"] = list(boundary)
        row = report["profiles"][0]["functions"][1]
        row["binding"]["external_assumptions"] = list(boundary)
        selected = _select(suite, report, self.ir)
        self.assertEqual(selected["status"], "passed")
        self.assertEqual(selected["cases"][1]["case"]["external_assumptions"], boundary)
        self.assertEqual(selected["external_assumptions"], list(boundary))
        for change in ("missing-boundary", "different-boundary", "mir", "counterevidence"):
            changed = copy.deepcopy(report)
            row = changed["profiles"][0]["functions"][1]
            if change == "missing-boundary":
                row["binding"]["external_assumptions"] = []
            elif change == "different-boundary":
                row["binding"]["external_assumptions"] = ["another-boundary"]
            elif change == "mir":
                row["checks"]["ir_to_rattle_mir"]["status"] = "unproved"
            else:
                row["counterevidence"]["status"] = "unproved"
            with self.subTest(change=change):
                self.assertEqual(_select(suite, changed, self.ir)["status"], "incomplete")
        for positive in (replace(self.suite.cases[0], external_assumptions=boundary),
                         replace(self.suite.cases[0], expected_outcome="conditional")):
            with self.subTest(positive=positive), self.assertRaises(SuiteError):
                replace(suite, cases=(positive, negative)).validate()

    def test_progress_is_separate_from_safety(self):
        report = self.select()
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["progress"]["status"], "unproved")

    def test_arbitrary_report_scope_output_and_existing_runs_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for options, output in (({"proof_scope": "source-contracts"}, root / "build/run"),
                                    ({}, root / "outside")):
                with self.subTest(options=options), self.assertRaises(SuiteError):
                    run_suite(self.suite, root, "unused", "unused", "unused", output, None, **options)
            (root / "build/run").mkdir(parents=True)
            with self.assertRaises(SuiteError):
                run_suite(self.suite, root, "unused", "unused", "unused", root / "build/run", None)
            (root / "build/link").symlink_to(root / "outside")
            with self.assertRaises(SuiteError):
                run_suite(self.suite, root, "unused", "unused", "unused", root / "build/link/run", None)


if __name__ == "__main__":
    unittest.main()
