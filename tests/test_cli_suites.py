"""Installed suite API transport with synthetic checker rows; no proof execution."""

import contextlib
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.cli import main, parser, run_verify, verification_suite
from cpp_contracts.reports import render_text, summarize
from cpp_contracts.runs import Run, load_run
from cpp_contracts.suites import Case, Suite


class SuiteCliTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.positive = 'clang:' + 'a' * 64
        self.negative = 'clang:' + 'b' * 64
        self.pending = 'clang:' + 'c' * 64
        self.plan = {'name': 'synthetic-policy', 'required_areas': ['cleanup'],
                     'cases': [{'name': 'positive', 'target_id': self.positive, 'profile_id': 'c++23-dev',
                                'areas': ['cleanup']},
                               {'name': 'negative', 'target_id': self.negative, 'profile_id': 'c++23-dev',
                                'areas': ['cleanup'], 'expected_outcome': 'violated'}],
                     'progress_premises': ['fair scheduling is not checked']}
        self.path = self.root / 'plan.json'
        self.path.write_text(json.dumps(self.plan))
        self.base = ['verify', '--source-root', str(self.root), '--compilation-database', str(self.root / 'db.json'),
                     '--profiles', str(self.root / 'profiles.json'), '--toolchain-lock', str(self.root / 'lock.json'),
                     '--profile', 'c++23-dev', '--output-directory', str(self.root / 'build/result'),
                     '--rattle-root', str(self.root / 'rattle'), '--antt', str(self.root / 'antt'),
                     '--antt-core', str(self.root / 'core'), '--bazel', str(self.root / 'bazel'),
                     '--suite', str(self.path)]

    def options(self, *extra):
        return parser().parse_args([*self.base, *extra])

    def test_json_uses_exact_installed_immutable_constructors(self):
        suite = verification_suite(self.options())
        self.assertIs(type(suite), Suite)
        self.assertIs(type(suite.cases[0]), Case)
        self.assertEqual(suite.cases[1].expected_outcome, 'violated')
        self.assertEqual(suite.progress_premises, ('fair scheduling is not checked',))
        self.plan['cases'][0]['name'] = 'mutated input'
        self.assertEqual(suite.cases[0].name, 'positive')

    def test_assessment_or_report_injection_fails_before_inventory(self):
        mutations = [lambda p: p.update(proof_scope='source-contracts'),
                     lambda p: p.update(report={'status': 'passed'}),
                     lambda p: p['cases'][0].update(target_id='not-canonical'),
                     lambda p: p['cases'][0].update(profile_id='unselected'),
                     lambda p: p['cases'][0].update(areas='cleanup'),
                     lambda p: p.update(cases=[p['cases'][0]]),
                     lambda p: p['cases'][0].update(expected_outcome='unproved')]
        for mutate in mutations:
            value = copy.deepcopy(self.plan)
            mutate(value)
            self.path.write_text(json.dumps(value))
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                verification_suite(self.options())
        self.path.write_text(json.dumps(self.plan))
        with patch('cpp_contracts.inventory.inventory') as inventory, contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main([*self.base, '--source-components']), 2)
            inventory.assert_not_called()

    def fixture(self, *, missing_mir=False):
        functions = []
        definitions = []
        for target, outcome, annotation in ((self.positive, 'proved', 'ready'),
                                             (self.negative, 'violated', 'ready'),
                                             (self.pending, 'unproved', 'pending')):
            checks = {name: {'status': 'checked'} for name in
                      ['source_contract', 'source_contract_kernel', 'ir_to_rattle_mir']}
            if missing_mir:
                checks['ir_to_rattle_mir']['status'] = 'unproved'
            functions.append({'target_id': target, 'qualified_name': target, 'outcome': outcome,
                              'annotation_status': annotation, 'source': {'file': 'original.cc', 'line': 1},
                              'checks': checks if annotation == 'ready' else {},
                              'binding': {'source_revision': 'synthetic', 'source_dirty': False,
                                          'external_assumptions': []},
                              'counterevidence': {'status': 'checked'}})
            definitions.append({'id': target, 'closure_status': 'extracted', 'dependencies': [], 'obligations': []})
        ir = {'kind': 'verification-ir', 'schema_version': 1,
              'semantics': 'synthetic-policy-only.v1', 'implementation': {'fingerprint': 'a' * 64}, 'profiles': [
            {'id': 'c++23-dev', 'status': 'extracted', 'functions': definitions},
            {'id': 'c++26-dev', 'status': 'unexamined', 'functions': []}]}
        report = {'schema_version': 1, 'kind': 'checked-verification', 'proof_scope': 'full',
                  'status': 'incomplete', 'trusted_components': ['synthetic-policy-only'],
                  'external_assumptions': [],
                  'progress': 'no bounded-safety, termination or eventual-completion claims are inferred',
                  'profiles': [
                      {'id': 'c++23-dev', 'status': 'checked', 'reason': None, 'functions': functions},
                      {'id': 'c++26-dev', 'status': 'unexamined', 'reason': 'not selected', 'functions': []}]}
        return ir, report

    def test_real_suite_api_invokes_full_driver_once_and_retains_complete_results(self):
        for missing_mir in (False, True):
            with self.subTest(missing_mir=missing_mir):
                ir, verification = self.fixture(missing_mir=missing_mir)
                output = self.root / 'build' / str(missing_mir)
                run = Run(output, self.root, 'verify')
                options = self.options('--strategy', 'lifetime', '--native-lifecycle-owner', self.positive,
                                       '--checked-target', 'c++23-dev=' + self.positive,
                                       '--checked-target', 'c++23-dev=' + self.negative)
                def mock_driver(*arguments, **kwargs):
                    directory = arguments[4]
                    directory.mkdir()
                    self.assertNotIn('proof_scope', kwargs)
                    self.assertIs(kwargs['source_evidence'], kwargs['strategy'].extension.evidence)
                    self.assertEqual(kwargs['checked_targets'], (('c++23-dev', self.positive),
                                                                ('c++23-dev', self.negative)))
                    for name, value in [('input-ir.json', ir), ('input-contracts.json', {'kind': 'contract-lint',
                                             'schema_version': 1, 'status': 'passed', 'profiles': ir['profiles'],
                                             'contracts': []}), ('report.json', verification)]:
                        (directory / name).write_text(json.dumps(value))
                    return verification
                inventory = {'kind': 'source-inventory', 'schema_version': 1,
                             'profiles': [{'id': 'c++23-dev', 'status': 'inventoried', 'functions': []}]}
                lint = {'kind': 'contract-lint', 'schema_version': 1, 'status': 'passed',
                        'profiles': inventory['profiles'], 'contracts': []}
                with patch('cpp_contracts.inventory.inventory', return_value=inventory), \
                        patch('cpp_contracts.contracts.lint', return_value=lint), \
                        patch('cpp_contracts.suites.runner.verify', side_effect=mock_driver) as driver:
                    code = run_verify(options, run)
                    self.assertEqual(code, 1 if missing_mir else 0)
                    driver.assert_called_once()
                run.finish(code)
                manifest, artifacts = load_run(output)
                suite_report = artifacts['suite-report.json']
                self.assertEqual(suite_report['status'], 'incomplete' if missing_mir else 'passed')
                self.assertEqual(suite_report['progress']['status'], 'unproved')
                self.assertEqual(len(suite_report['annotation_backlog']), 1)
                self.assertEqual(artifacts['verification.json'], verification)
                self.assertEqual(manifest['verification_request']['suite'], 'synthetic-policy')
                report = summarize(output)
                text = render_text(report)
                self.assertIn('suite case positive:', text)
                self.assertIn('recorded=violated', text)
                self.assertIn('annotation backlog: 1', text)
                self.assertIn('progress: unproved', text)
                self.assertIn('c++26-dev: unexamined', text)
                self.assertEqual(report['current_proof_status'], 'unproved')
                self.assertTrue((output / 'suite/suite.json').is_file())
                self.assertTrue((output / 'suite/verification/report.json').is_file())
                run.fail('partial suite interrupted', interrupted=True)
                partial = summarize(output)
                self.assertIn('suite-report.json', partial['omitted_partial_proof_artifacts'])
                self.assertNotIn('source-proof-suite', {s['kind'] for s in partial['stages']})


if __name__ == '__main__':
    unittest.main()
