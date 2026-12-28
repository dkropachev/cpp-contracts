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
                     lambda ir: ir.update(schema_version=5),
                     lambda ir: ir.update(schema_version=6),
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

    def test_producer_progress_string_renders_without_promoting_progress(self):
        progress = 'no bounded-safety, termination or eventual-completion claims are inferred'
        for kind in ('checked-verification', 'source-contract-assessment'):
            with self.subTest(kind=kind):
                run = self.run_record()
                proof = {'schema_version': 1, 'kind': kind, 'status': 'unproved', 'progress': progress,
                         'profiles': [{'id': 'examined', 'status': 'checked', 'functions': []}]}
                run.add('verification.json', proof)
                run.finish(1)
                report = summarize(run.directory)
                self.assertIn('progress: ' + progress, render_text(report))
                self.assertEqual(report['artifacts']['verification.json'], proof)

    def test_absent_partial_or_changed_fingerprints_do_not_join_dependency_closure(self):
        fields = ('source_fingerprint', 'dependency_fingerprint', 'ir_fingerprint')
        full = dict.fromkeys(fields, 'a' * 64)
        for binding, recorded, joined in (({}, {}, False),
                ({fields[0]: 'a' * 64}, {fields[0]: 'a' * 64}, False),
                (dict.fromkeys(fields, 'b' * 64), full, False), (full, full, True)):
            with self.subTest(binding=binding, recorded=recorded):
                ir = {'profiles': [{'id': 'examined', 'functions': [{
                    'id': 'target', 'closure_status': 'extracted', 'dependencies': ['internal'], **recorded}]}]}
                proof = {'schema_version': 1, 'kind': 'checked-verification', 'status': 'unproved',
                         'profiles': [{'id': 'examined', 'status': 'checked', 'functions': [{
                             'target_id': 'target', 'outcome': 'unproved', 'annotation_status': 'ready',
                             'binding': binding}]}]}
                function = overview(proof, ir)['profiles'][0]['functions'][0]
                self.assertEqual(function['dependency_status'], 'extracted' if joined else 'not-recorded')
                self.assertEqual(function['dependencies'], ['internal'] if joined else [])

    def test_dependency_lookup_scans_once_and_requires_unique_targets_per_profile(self):
        class CountedEntries(list):
            scans = 0

            def __iter__(self):
                self.scans += 1
                return super().__iter__()

        fresh = dict.fromkeys(('source_fingerprint', 'dependency_fingerprint', 'ir_fingerprint'), 'a' * 64)
        for kind, argument, collection, key in (
            ('checked-verification', 'ir', 'functions', 'id'),
            ('source-contract-assessment', 'ir', 'functions', 'id'),
            ('shared-verification-report', 'shared_input', 'units', 'target_id'),
        ):
            with self.subTest(kind=kind):
                binding = {'unit_fingerprint': 'b' * 64, 'freshness': fresh} if argument == 'shared_input' else fresh
                unique = {key: 'one', 'closure_status': 'extracted', 'dependencies': ['first', 'second'], **binding}
                duplicate = {**unique, key: 'twice'}
                triple = {**unique, key: 'three'}
                entries = CountedEntries([triple, duplicate, unique, triple, triple])
                companion = {'profiles': [
                    {'id': 'p', collection: entries},
                    {'id': 'q', collection: [{**unique, 'dependencies': ['other']}]},
                    {'id': 'p', collection: [{key: 'twice'}]},  # Stale but still ambiguous.
                    {'id': 'unused', collection: None},
                ]}
                targets = ['one', 'three', 'twice', 'absent', 'one', 'one']
                functions = [{'target_id': target, 'outcome': 'unproved', 'annotation_status': 'ready',
                              'binding': binding, 'evidence_stages': [i]} for i, target in enumerate(targets)]
                functions[-2]['binding'] = {}  # Each occurrence needs its own freshness check.
                proof = {'schema_version': 1, 'kind': kind, 'profiles': [
                    {'id': 'p', 'status': 'checked', 'functions': functions},
                    {'id': 'q', 'status': 'checked', 'functions': functions[:1]},
                ]}
                first, second = overview(proof, **{argument: companion})['profiles']
                self.assertEqual([f['target_id'] for f in first['functions']], targets)
                self.assertEqual([f['evidence_stages'] for f in first['functions']], [[i] for i in range(len(targets))])
                joined = ('extracted', ['first', 'second'])
                missing = ('not-recorded', [])
                self.assertEqual([(f['dependency_status'], f['dependencies']) for f in first['functions']],
                                 [joined, missing, missing, missing, missing, joined])
                self.assertEqual(second['functions'][0]['dependencies'], ['other'])
                self.assertEqual(entries.scans, 1)

    def test_dependency_lookup_preserves_non_string_and_missing_target_behavior(self):
        from cpp_contracts.runs import RunError

        binding = dict.fromkeys(('source_fingerprint', 'dependency_fingerprint', 'ir_fingerprint'), 'a' * 64)
        entry = {'id': ['target'], 'closure_status': 'extracted', 'dependencies': ['internal'], **binding}
        ir = {'profiles': [{'id': 'p', 'functions': [entry]}]}
        function = {'outcome': 'unproved', 'annotation_status': 'ready', 'binding': binding}
        functions = [{**function, 'target_id': 'other'}, {**function, 'target_id': ['target']}]
        proof = {'schema_version': 1, 'kind': 'checked-verification',
                 'profiles': [{'id': 'p', 'status': 'checked', 'functions': functions}]}
        rows = overview(proof, ir)['profiles'][0]['functions']
        self.assertEqual([row['dependencies'] for row in rows], [[], ['internal']])
        functions.append(function)
        self.assertEqual(overview(proof)['profiles'][0]['functions'][-1]['dependency_status'], 'not-recorded')
        with self.assertRaisesRegex(KeyError, 'target_id'):
            overview(proof, ir)
        ir['profiles'][0]['functions'] = [None]
        functions[0]['outcome'] = 'invalid'
        with self.assertRaisesRegex(RunError, 'unknown proof outcome'):
            overview(proof, ir)

    def test_legacy_ir_metadata_and_function_identities_are_checked(self):
        for version in (1, 2):
            original = {'schema_version': version, 'kind': 'verification-ir', 'semantics': 'historical',
                        'implementation': {'fingerprint': 'a' * 64},
                        'profiles': [{'id': 'examined', 'status': 'extracted', 'functions': [{'id': 'target'}]}]}
            self.assertEqual(overview(original)['profiles'][0]['function_count'], 1)
            for mutate in (lambda r: r.pop('semantics'), lambda r: r.update(implementation={}),
                           lambda r: r['profiles'][0].update(functions=[{}]),
                           lambda r: r['profiles'][0].update(functions=[{'id': 'target'}, {'id': 'target'}])):
                value = copy.deepcopy(original)
                mutate(value)
                with self.subTest(version=version, mutation=mutate):
                    run = self.run_record()
                    run.add('ir.json', value)
                    run.finish(1)
                    code, stdout, stderr = self.report(run)
                    self.assertEqual(code, 2)
                    self.assertEqual(stdout, '')
                    self.assertIn('tool-error', stderr)

    def test_registered_resource_preflight_is_inspectable_in_both_formats(self):
        for status in ('passed', 'failed', 'tool-error'):
            with self.subTest(status=status):
                resources = {'schema_version': 1, 'kind': 'proof-resource-preflight', 'scope': 'container',
                             'status': status, 'failures': ['insufficient memory'] if status == 'failed' else []}
                if status == 'tool-error':
                    resources['diagnostic'] = 'cgroup unavailable'
                run = self.run_record()
                run.add('resources.json', resources)
                run.finish(0 if status == 'passed' else 2)
                code, stdout, stderr = self.report(run)
                self.assertEqual(code, 0 if status == 'passed' else 2, stderr)
                report = json.loads(stdout)
                self.assertEqual(report['artifacts']['resources.json'], resources)
                self.assertIn('resource scope: container', render_text(report))

    def test_annotation_coverage_renders_completeness_profiles_and_unproved_status(self):
        coverage = {'schema_version': 1, 'kind': 'annotation-coverage', 'status': 'passed',
                    'annotation_completeness': 'complete-in-inventoried-inputs',
                    'counts': {'backlog': 0, 'complete': 4, 'required': 0},
                    'whole_library_status': 'unexamined; only supplied translation units and their includes are inventoried',
                    'proof_status': 'unproved',
                    'profiles': [{'id': 'c++23-dev', 'status': 'inventoried', 'reason': None},
                                 {'id': 'c++26-release', 'status': 'unexamined', 'reason': 'not selected'}]}
        run = self.run_record()
        run.add('coverage.json', coverage)
        run.finish(0)
        report = summarize(run.directory)
        stage = next(row for row in report['stages'] if row['kind'] == 'annotation-coverage')
        self.assertEqual(stage['annotation_completeness'], 'complete-in-inventoried-inputs')
        self.assertEqual(stage['proof_status'], 'unproved')
        self.assertEqual(stage['counts'], {'backlog': 0, 'complete': 4, 'required': 0})
        text = render_text(report)
        self.assertIn('complete-in-inventoried-inputs', text)
        self.assertIn('unproved', text)
        self.assertIn('backlog=0, complete=4, required=0', text)
        self.assertIn('c++26-release: unexamined (not selected)', text)
        self.assertEqual(report['current_proof_status'], 'unproved')

    def test_interrupted_incremental_run_omits_shared_report_and_index_artifacts(self):
        run = self.run_record()
        run.add('verification.json', {'schema_version': 1, 'kind': 'shared-verification-report',
                                      'status': 'proved', 'profiles': []})
        run.add('index.json', {'schema_version': 1, 'kind': 'incremental-verification-index',
                               'profiles': {'c++23-dev': {'status': 'extracted', 'units': {}}}})
        run.fail('interrupted after writing incremental artifacts', interrupted=True)
        code, stdout, stderr = self.report(run)
        self.assertEqual(code, 130, stderr)
        report = json.loads(stdout)
        self.assertEqual(set(report['omitted_partial_proof_artifacts']), {'verification.json', 'index.json'})
        self.assertNotIn('verification.json', report['artifacts'])
        self.assertNotIn('index.json', report['artifacts'])
        text = render_text(report)
        self.assertIn('Omitted partial proof artifacts:', text)
        self.assertIn('verification.json', text)
        self.assertIn('index.json', text)

    def test_interrupted_run_omits_replay_bundle_and_overview_rejects_tampered_replay_bundle(self):
        from cpp_contracts.reports import overview
        from cpp_contracts.runs import RunError, fingerprint

        rb_body = {
            'schema_version': 1,
            'kind': 'verification-replay-bundle',
            'strategy': 'async',
            'language': 'cpp',
            'proof_scope': 'full',
            'report_status': 'conditional',
            'source_mappings': {'profiles': {'c++23-dev': {'status': 'checked', 'targets': {}}}},
            'coverage': {'total_targets': 0, 'complete': False},
            'progress': {'status': 'unproved', 'discharged_by_safety': False, 'premises': ['fair-scheduler']},
        }
        rb = {**rb_body, 'bundle_sha256': fingerprint(rb_body)}
        ov = overview(rb)
        self.assertEqual(ov['kind'], 'verification-replay-bundle')
        self.assertEqual(ov['strategy'], 'async')

        # Tampered digest rejected
        tampered = {**rb, 'report_status': 'proved'}
        with self.assertRaisesRegex(RunError, 'integrity digest mismatch'):
            overview(tampered)

        # Illegally claiming discharged_by_safety=True rejected
        bad_prog_body = {**rb_body, 'progress': {'status': 'proved', 'discharged_by_safety': True, 'premises': []}}
        bad_prog = {**bad_prog_body, 'bundle_sha256': fingerprint(bad_prog_body)}
        with self.assertRaisesRegex(RunError, 'discharge progress'):
            overview(bad_prog)

        # Interrupted run omits replay-bundle.json
        run = self.run_record()
        run.add('replay-bundle.json', rb)
        run.fail('interrupted after writing replay bundle', interrupted=True)
        code, stdout, stderr = self.report(run)
        self.assertEqual(code, 130, stderr)
        report = json.loads(stdout)
        self.assertIn('replay-bundle.json', report['omitted_partial_proof_artifacts'])
        self.assertNotIn('replay-bundle.json', report['artifacts'])

    def test_shared_verification_joins_shared_input_dependencies_only_on_matching_fingerprints(self):
        fresh = {'source_fingerprint': 'a' * 64, 'dependency_fingerprint': 'b' * 64, 'ir_fingerprint': 'c' * 64}
        unit_fp = 'd' * 64
        shared_input = {
            'schema_version': 1,
            'kind': 'shared-verification-input',
            'profiles': [{
                'id': 'c++23-dev',
                'status': 'extracted',
                'units': [{
                    'target_id': 'clang:' + '1' * 64,
                    'closure_status': 'extracted',
                    'dependencies': [{'target_id': 'clang:' + '2' * 64, 'kind': 'internal'}],
                    'unit_fingerprint': unit_fp,
                    'freshness': fresh,
                }],
            }],
        }
        for binding, joined in (
            ({'source_revision': 'r1', 'source_dirty': False, 'unit_fingerprint': unit_fp, 'freshness': fresh}, True),
            ({'source_revision': 'r1', 'source_dirty': False, 'unit_fingerprint': 'e' * 64, 'freshness': fresh}, False),
            ({'source_revision': 'r1', 'source_dirty': False, 'unit_fingerprint': unit_fp,
              'freshness': {**fresh, 'ir_fingerprint': 'f' * 64}}, False),
            ({'source_revision': 'r1', 'source_dirty': False}, False),
        ):
            with self.subTest(joined=joined, binding=binding):
                proof = {
                    'schema_version': 1,
                    'kind': 'shared-verification-report',
                    'status': 'conditional',
                    'proof_scope': 'full',
                    'external_assumptions': ['allocator-bounded'],
                    'profiles': [
                        {'id': 'c++23-dev', 'status': 'checked', 'functions': [{
                            'target_id': 'clang:' + '1' * 64,
                            'qualified_name': 'demo::fn',
                            'source': {'file': 'src/demo.cc', 'line': 12},
                            'annotation_status': 'ready',
                            'outcome': 'conditional',
                            'cache_status': 'hit',
                            'reused': True,
                            'binding': {**binding, 'external_assumptions': ['allocator-bounded']},
                            'checks': {'source_contract': {'status': 'checked'}},
                            'obligations': {'source_contract': 'proofs/Lib.antt'},
                        }]},
                        {'id': 'c++26-release', 'status': 'unexamined', 'reason': 'not selected', 'functions': []},
                    ],
                }
                stage = overview(proof, shared_input=shared_input)
                fn = stage['profiles'][0]['functions'][0]
                self.assertEqual(fn['dependency_status'], 'extracted' if joined else 'not-recorded')
                self.assertEqual(len(fn['dependencies']), 1 if joined else 0)
                self.assertEqual(fn['cache_status'], 'hit')
                self.assertTrue(fn['reused'])
                if joined:
                    run = self.run_record()
                    run.add('shared-input.json', shared_input)
                    run.add('verification.json', proof)
                    run.finish(1)
                    text = render_text(summarize(run.directory))
                    self.assertIn('external assumption: allocator-bounded', text)
                    self.assertIn('src/demo.cc:12: demo::fn: conditional; annotation=ready; dependencies=extracted; cache=hit', text)
                    self.assertIn('c++26-release: unexamined', text)

    def test_coverage_baseline_and_ci_test_stages_render_structured_details(self):
        run = self.run_record()
        run.add('baseline.json', {'schema_version': 1, 'kind': 'ci-baseline', 'revision': 'a' * 40,
                                  'path': 'contracts/baseline.json', 'sha256': 'b' * 64})
        run.add('coverage.json', {
            'schema_version': 1, 'kind': 'annotation-coverage', 'status': 'passed',
            'annotation_completeness': 'backlog', 'whole_library_status': 'scoped',
            'counts': {'backlog': 4, 'complete': 1, 'required': 0}, 'proof_status': 'unproved',
            'profiles': [
                {'id': 'c++23-dev', 'status': 'inventoried'},
                {'id': 'c++26-release', 'status': 'unexamined', 'reason': 'not selected'},
            ],
            'diagnostics': [],
        })
        run.add('tests.json', {
            'schema_version': 1, 'kind': 'ci-test-execution', 'status': 'passed', 'suite': 'proof',
            'proof_selection': 'cli-positive', 'tests_selected': 6, 'tests_run': 6,
            'skipped': [], 'failures': [], 'errors': [], 'expected_failures': [],
        })
        run.finish(0)
        summary = summarize(run.directory)
        text = render_text(summary)
        self.assertIn('baseline: ' + 'a' * 40 + ':contracts/baseline.json (sha256=' + 'b' * 64 + ')', text)
        self.assertIn('coverage: completeness=backlog, whole_library=scoped, proof_status=unproved', text)
        self.assertIn('coverage counts: backlog=4, complete=1, required=0', text)
        self.assertIn('suite: proof (cli-positive), ran=6/6, skipped=0, failures=0, errors=0', text)
        self.assertEqual(summary['current_proof_status'], 'unproved')

    def test_complete_coverage_gate_report_validates_renders_and_omits_when_interrupted(self):
        from cpp_contracts.runs import RunError, fingerprint

        gate_body = {
            'schema_version': 1,
            'kind': 'complete-coverage-gate-report',
            'status': 'passed',
            'overall_verdict': 'conditional',
            'unconditional_proved': False,
            'exit_code': 0,
            'language': 'cpp',
            'source_revision': 'a' * 40,
            'source_dirty': False,
            'scope': {
                'whole_project_complete': True,
                'declared_profiles': ['c++23-dev'],
                'examined_profiles': ['c++23-dev'],
                'unexamined_profiles': [],
                'unobserved_source_files': [],
                'unexamined_dimensions': [],
            },
            'coverage': {
                'annotations': {'ready': 2, 'pending': 0},
                'proof_outcomes': {o: (2 if o == 'conditional' else 0) for o in OUTCOMES},
            },
            'profiles': [{
                'id': 'c++23-dev',
                'status': 'checked',
                'function_count': 2,
                'annotations': {'ready': 2, 'pending': 0},
                'proof_outcomes': {o: (2 if o == 'conditional' else 0) for o in OUTCOMES},
            }],
            'active_assumptions': {'ids': ['fair-scheduler'], 'structured': [], 'trusted_components': ['rattle']},
            'progress': {'status': 'unproved', 'discharged_by_safety': False, 'premises': ['fair-scheduler']},
            'boundaries': None,
            'clean_incremental_equivalence': {'required': False, 'checked': False, 'all_equivalent': False, 'comparisons': []},
            'telemetry': {'total_wall_seconds': 1.5, 'proof_wall_seconds': 0.9, 'peak_rss_kib': 65536, 'evidence_hits': 1, 'evidence_misses': 1},
            'replay_commands': {'gate': 'python3 -m cpp_contracts coverage-gate ...', 'profiles': {}, 'bundles': []},
            'blockers': [],
            'limits': [],
        }
        gate = {**gate_body, 'report_sha256': fingerprint(gate_body)}
        ov = overview(gate)
        self.assertEqual(ov['kind'], 'complete-coverage-gate-report')
        self.assertEqual(ov['overall_verdict'], 'conditional')
        self.assertIs(ov['unconditional_proved'], False)

        # Tampered digest fails closed
        with self.assertRaisesRegex(RunError, 'integrity digest mismatch'):
            overview({**gate, 'overall_verdict': 'proved'})

        # Progress discharged_by_safety=True fails closed
        bad_prog_body = copy.deepcopy(gate_body)
        bad_prog_body['progress']['discharged_by_safety'] = True
        with self.assertRaisesRegex(RunError, 'discharge progress'):
            overview({**bad_prog_body, 'report_sha256': fingerprint(bad_prog_body)})

        # Illegal unconditional_proved=True with active assumptions fails closed
        bad_uncond_body = copy.deepcopy(gate_body)
        bad_uncond_body['overall_verdict'] = 'proved'
        bad_uncond_body['unconditional_proved'] = True
        with self.assertRaisesRegex(RunError, 'unconditional_proved'):
            overview({**bad_uncond_body, 'report_sha256': fingerprint(bad_uncond_body)})

        # Completed run summarizes and renders cleanly
        run = self.run_record()
        run.add('gate-report.json', gate)
        run.finish(0)
        text = render_text(summarize(run.directory))
        self.assertIn('gate verdict: conditional (unconditional_proved=False, exit=0)', text)
        self.assertIn('gate coverage: annotations ready=2 pending=0', text)
        self.assertIn('gate telemetry: total=1.5s, proof=0.9s', text)

        # Interrupted run omits partial gate report
        interrupted = self.run_record()
        interrupted.add('gate-report.json', gate)
        interrupted.fail('interrupted mid-gate', interrupted=True)
        code, stdout, stderr = self.report(interrupted)
        self.assertEqual(code, 130, stderr)
        rep = json.loads(stdout)
        self.assertIn('gate-report.json', rep['omitted_partial_proof_artifacts'])
        self.assertNotIn('gate-report.json', rep['artifacts'])

    def test_complete_coverage_gate_report_rejects_cross_field_passed_inconsistencies(self):
        """Finding 3: every status='passed' and unconditional_proved=True invariant fails closed."""
        from cpp_contracts.coverage_gate import CoverageGateError, validate_gate_report
        from cpp_contracts.runs import RunError, fingerprint

        base_conditional = {
            'schema_version': 1,
            'kind': 'complete-coverage-gate-report',
            'status': 'passed',
            'overall_verdict': 'conditional',
            'unconditional_proved': False,
            'exit_code': 0,
            'language': 'cpp',
            'source_revision': 'a' * 40,
            'source_dirty': False,
            'scope': {
                'whole_project_complete': True,
                'declared_profiles': ['c++23-dev'],
                'examined_profiles': ['c++23-dev'],
                'unexamined_profiles': [],
                'unobserved_source_files': [],
                'unexamined_dimensions': [],
            },
            'coverage': {
                'annotations': {'ready': 2, 'pending': 0},
                'proof_outcomes': {o: (2 if o == 'conditional' else 0) for o in OUTCOMES},
                'unobserved_source_file_count': 0,
                'reachable_helpers': {'total': 0, 'checked': 0, 'unchecked': 0},
            },
            'profiles': [{
                'id': 'c++23-dev',
                'status': 'checked',
                'function_count': 2,
                'annotations': {'ready': 2, 'pending': 0},
                'proof_outcomes': {o: (2 if o == 'conditional' else 0) for o in OUTCOMES},
            }],
            'active_assumptions': {'ids': ['fair-scheduler'], 'structured': [], 'trusted_components': ['rattle']},
            'progress': {'status': 'unproved', 'discharged_by_safety': False, 'premises': ['fair-scheduler']},
            'boundaries': None,
            'clean_incremental_equivalence': {'required': False, 'checked': False, 'all_equivalent': False, 'comparisons': []},
            'telemetry': {'total_wall_seconds': 1.5, 'proof_wall_seconds': 0.9, 'peak_rss_kib': 65536, 'evidence_hits': 1, 'evidence_misses': 1},
            'replay_commands': {'gate': 'python3 -m cpp_contracts coverage-gate ...', 'profiles': {}, 'bundles': []},
            'blockers': [],
            'limits': [],
        }

        bad_passed_cases = [
            ('verdict-unproved', lambda r: r.update(overall_verdict='unproved')),
            ('nonzero-exit', lambda r: r.update(exit_code=1)),
            ('incomplete-scope-flag', lambda r: r['scope'].update(whole_project_complete=False)),
            ('unexamined-profile', lambda r: r['scope'].update(unexamined_profiles=['c++26-release'])),
            ('unobserved-file', lambda r: r['scope'].update(unobserved_source_files=[{'profile_id': 'c++23-dev', 'file': 'a.cc'}])),
            ('pending-annotations', lambda r: r['coverage']['annotations'].update(pending=1)),
            ('nonempty-blockers', lambda r: r.update(blockers=[{'code': 'x', 'severity': 'error', 'exit_class': 1, 'message': 'm'}])),
            ('violated-outcome', lambda r: r['coverage']['proof_outcomes'].update(violated=1)),
            ('unproved-outcome', lambda r: r['coverage']['proof_outcomes'].update(unproved=1)),
            ('tool-error-outcome', lambda r: r['coverage']['proof_outcomes'].update({'tool-error': 1})),
            ('unsupported-without-boundary', lambda r: r['coverage']['proof_outcomes'].update(unsupported=1)),
            ('failed-boundaries', lambda r: r.update(boundaries={'status': 'failed', 'entry_count': 1, 'accounted_count': 1, 'violation_count': 1})),
            ('unverified-required-equivalence', lambda r: r.update(clean_incremental_equivalence={'required': True, 'checked': True, 'all_equivalent': False, 'comparisons': []})),
            ('uncond-with-conditional-outcome', lambda r: (
                r.update(overall_verdict='proved', unconditional_proved=True),
                r['active_assumptions'].update(ids=[]),
            )),
            ('uncond-with-unexamined-dimension', lambda r: (
                r.update(overall_verdict='proved', unconditional_proved=True),
                r['active_assumptions'].update(ids=[]),
                r['coverage']['proof_outcomes'].update(conditional=0, proved=2),
                r['scope'].update(unexamined_dimensions=['aarch64']),
            )),
        ]
        for label, mutate in bad_passed_cases:
            with self.subTest(case=label):
                forged = copy.deepcopy(base_conditional)
                mutate(forged)
                signed = {**forged, 'report_sha256': fingerprint(forged)}
                with self.assertRaises(CoverageGateError):
                    validate_gate_report(signed)
                with self.assertRaises(RunError):
                    overview(signed)


if __name__ == "__main__":
    unittest.main()
