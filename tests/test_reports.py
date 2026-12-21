"""Historical report/state regressions only; no compiler or proof execution."""

import contextlib
import copy
import gzip
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.cli import main
from cpp_contracts.runs import Run
from cpp_contracts.reports import OUTCOMES, overview, render_text, summarize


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

    def lifetime_report(self):
        data = gzip.decompress((Path(__file__).parent / 'fixtures/reports/lifetime-v4.json.gz').read_bytes())
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         'd3b60ba796a33bc1b2f76ce6e4e48bd3a77b8126df0140fa28a0eaf26a6b6909')
        return json.loads(data)

    def test_actual_historical_v4_ir_retains_every_profile_without_current_proof_claim(self):
        ir = self.lifetime_report()
        run = self.run_record()
        run.add('ir.json', ir)
        run.finish(1)
        code, stdout, stderr = self.report(run)
        self.assertEqual(code, 1, stderr)
        report = json.loads(stdout)
        stage = next(row for row in report['stages'] if row['kind'] == 'verification-ir')
        self.assertEqual(stage['schema_version'], 4)
        self.assertEqual(stage['semantics'], 'cpp-contracts.record-lifetime-cpp23.v4')
        self.assertEqual(stage['profiles'][0]['function_count'], 17)
        self.assertEqual(sum(p['status'] == 'unexamined' for p in stage['profiles']), 5)
        self.assertEqual(report['current_proof_status'], 'unproved')
        self.assertEqual(report['current_source_status'], 'not-revalidated')

    def test_v4_number_does_not_admit_other_dialects_or_malformed_lifetime_ir(self):
        original = self.lifetime_report()
        mutations = [lambda ir: ir.update(semantics='foreign.v4'),
                     lambda ir: ir.update(schema_version=True),
                     lambda ir: ir.update(schema_version=3),
                     lambda ir: ir['profiles'][0]['functions'][0]['body'].update(op='unknown')]
        for mutate in mutations:
            ir = copy.deepcopy(original)
            mutate(ir)
            with self.subTest(mutation=mutate):
                run = self.run_record()
                run.add('ir.json', ir)
                run.finish(1)
                code, stdout, stderr = self.report(run)
                self.assertEqual(code, 2)
                self.assertEqual(stdout, '')
                self.assertIn('tool-error', stderr)

    def test_proof_selection_outcomes_and_assumptions_remain_separate_in_both_formats(self):
        # Presentation-only statuses; these synthetic rows are not checker evidence.
        target = 'clang:' + 'a' * 64
        proof = {'schema_version': 1, 'kind': 'checked-verification', 'status': 'incomplete',
                 'proof_scope': 'full', 'checked_targets': [['examined', target]],
                 'selected_definitions': [target], 'native_lifecycle_owners': [target],
                 'source_evidence': {'status': 'validated', 'proof_status': 'unproved'},
                 'profiles': [{'id': 'examined', 'status': 'checked', 'functions': []},
                              {'id': 'other', 'status': 'unexamined', 'functions': []}]}
        for index, outcome in enumerate(OUTCOMES):
            proof['profiles'][0]['functions'].append({
                'target_id': target if index == 0 else 'row-' + str(index), 'qualified_name': outcome,
                'annotation_status': 'pending' if outcome == 'unproved' else 'ready', 'outcome': outcome,
                'reason': 'not selected' if outcome == 'unproved' else outcome,
                'binding': {'source_revision': 'historical', 'source_dirty': False,
                            'external_assumptions': ['allocation-boundary'] if outcome == 'conditional' else []},
                'checks': {}, 'obligations': {'source': 'retained/original.antt'}})
        stage = overview(proof)
        self.assertEqual(stage['profiles'][0]['proof_outcomes'], dict.fromkeys(OUTCOMES, 1))
        self.assertEqual(stage['profiles'][0]['annotations'], {'pending': 1, 'ready': 5})
        run = self.run_record()
        run.add('verification.json', proof)
        run.finish(1)
        report = summarize(run.directory)
        text = render_text(report)
        self.assertIn('selected proof target: examined=' + target, text)
        self.assertIn('assumption: allocation-boundary', text)
        self.assertIn('other: unexamined', text)
        self.assertIn('reason: not selected', text)
        self.assertEqual(report['current_proof_status'], 'unproved')
        self.assertEqual(report['artifacts']['verification.json'], proof)


if __name__ == "__main__":
    unittest.main()
