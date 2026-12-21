"""Historical report/state regressions only; no compiler or proof execution."""

import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.cli import main
from cpp_contracts.runs import Run


class HistoricalReportTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.source = Path(temporary.name)
        self.sequence = 0

    def run_record(self):
        self.sequence += 1
        run = Run(self.source / "build" / str(self.sequence), self.source, "scaffold")
        run.add("scaffold.json", {"schema_version": 1, "kind": "contract-scaffold",
                                  "created": [], "proof_status": "unproved"})
        return run

    def report(self, run):
        stdout, stderr = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            code = main(["report", "--run", str(run.directory), "--format", "json"])
        return code, stdout.getvalue(), stderr.getvalue()

    def test_incomplete_manifest_cannot_supply_success_or_arbitrary_exit_code(self):
        for state in ("running", "interrupted", "tool-error"):
            for code in (0, 1, True, "130", None):
                with self.subTest(state=state, code=code):
                    run = self.run_record()
                    run.manifest.update(state=state, exit_code=code)
                    run.save()
                    actual, stdout, stderr = self.report(run)
                    self.assertEqual(actual, 2)
                    self.assertEqual(stdout, "")
                    self.assertIn("cpp-contracts tool-error:", stderr)

    def test_real_run_transitions_preserve_incomplete_and_historical_exit_meanings(self):
        for transition, expected in (("running", 2), ("interrupted", 130),
                                     ("tool-error", 2), ("completed", 0)):
            with self.subTest(transition=transition):
                run = self.run_record()
                if transition == "completed":
                    run.finish(0)
                elif transition != "running":
                    run.fail("unfinished invocation", interrupted=transition == "interrupted")
                code, stdout, stderr = self.report(run)
                self.assertEqual(code, expected, stderr)
                report = json.loads(stdout)
                self.assertEqual(report["evidence_state"], "recorded-not-revalidated"
                                 if transition == "completed" else "incomplete-run")
                self.assertEqual(report["current_proof_status"], "unproved")

    def test_valid_interruption_omits_retained_partial_proof_outcomes(self):
        run = self.run_record()
        # A synthetic partial artifact tests presentation, never proof validity.
        run.add("verification.json", {"schema_version": 1, "kind": "checked-verification",
                                      "status": "proved", "profiles": []})
        run.fail("interrupted after retaining a partial artifact", interrupted=True)
        code, stdout, stderr = self.report(run)
        self.assertEqual(code, 130, stderr)
        report = json.loads(stdout)
        self.assertEqual(report["omitted_partial_proof_artifacts"], ["verification.json"])
        self.assertNotIn("verification.json", report["artifacts"])
        self.assertTrue(all(stage["kind"] != "checked-verification" for stage in report["stages"]))


if __name__ == "__main__":
    unittest.main()
