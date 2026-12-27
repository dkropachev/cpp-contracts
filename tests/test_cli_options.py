"""Pure installed-API and dispatch tests; mocked checks are never proof evidence."""

import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.cli import main, parser, run_source, run_verify, verification_selection, verification_strategy
from cpp_contracts.runs import Run, RunError, load_run
from tests.test_shared_interface import make_bundle, make_min_unit


class VerificationOptionsTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.target = 'clang:' + 'a' * 64
        self.owner = 'clang:' + 'b' * 64
        self.builtin = 'clang:' + 'c' * 64
        self.base = ['verify', '--source-root', str(self.root), '--compilation-database', str(self.root / 'db.json'),
                     '--profiles', str(self.root / 'profiles.json'), '--toolchain-lock', str(self.root / 'lock.json'),
                     '--profile', 'c++23-dev', '--output-directory', str(self.root / 'build/result'),
                     '--rattle-root', str(self.root / 'rattle'), '--antt', str(self.root / 'antt'),
                     '--antt-core', str(self.root / 'core'), '--bazel', str(self.root / 'bazel')]

    def options(self, *arguments):
        return parser().parse_args([*self.base, *arguments])

    def test_default_selection_keeps_existing_scalar_and_named_strategy_paths(self):
        options = self.options()
        self.assertEqual(verification_selection(options), {
            'selected_definitions': None, 'native_lifecycle_owners': None, 'checked_targets': None})
        self.assertIsNone(verification_strategy(options))
        for name in ('lifetime', 'async', 'state-preservation'):
            with self.subTest(strategy=name):
                strategy = verification_strategy(self.options('--strategy', name))
                self.assertEqual(strategy.schema_version, 6)
                self.assertEqual(strategy.semantics, "cpp-contracts.record-lifetime-cpp23.v6")

    def test_installed_lifetime_collector_is_shared_with_its_extension(self):
        from cpp_contracts.lifetime.evidence import LifetimeEvidence
        options = self.options('--strategy', 'lifetime', '--native-lifecycle-owner', self.owner,
                               '--builtin-target', self.builtin, '--selected-definition', self.target,
                               '--checked-target', 'c++23-dev=' + self.target)
        selected = verification_selection(options)
        strategy = verification_strategy(options)
        self.assertIs(type(strategy.source_evidence), LifetimeEvidence)
        self.assertIs(strategy.extension.evidence, strategy.source_evidence)
        self.assertEqual(strategy.source_evidence.native_lifecycle_owners, (self.owner,))
        self.assertEqual(strategy.source_evidence.builtin_targets, (self.builtin,))
        self.assertEqual(selected['selected_definitions'], (self.target,))
        self.assertEqual(selected['checked_targets'], (('c++23-dev', self.target),))
        self.assertEqual(strategy.identity()['builtin_targets'], [self.builtin])

    def test_invalid_or_duplicate_selections_fail_before_source_or_tools(self):
        cases = [('--checked-target', 'other=' + self.target), ('--checked-target', self.target),
                 ('--checked-target', 'c++23-dev=not-canonical'),
                 ('--checked-target', 'c++23-dev=' + self.target, '--checked-target', 'c++23-dev=' + self.target)]
        for flag in ('--selected-definition', '--native-lifecycle-owner', '--builtin-target'):
            cases.extend([(flag, 'wrong'), (flag, self.target, flag, self.target)])
        for arguments in cases:
            with self.subTest(arguments=arguments), self.assertRaises(RunError):
                verification_selection(self.options('--strategy', 'lifetime', *arguments))
        with patch('cpp_contracts.inventory.inventory') as inventory, contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main([*self.base, '--checked-target', 'other=' + self.target]), 2)
            inventory.assert_not_called()
        manifest, artifacts = load_run(self.root / 'build/result')
        self.assertEqual(manifest['state'], 'tool-error')
        self.assertEqual(artifacts, {})

    def test_only_supported_lifetime_options_can_construct_a_native_collector(self):
        for strategy in ('scalar', 'async', 'state-preservation'):
            for flag, value in (('--native-lifecycle-owner', self.owner), ('--builtin-target', self.builtin),
                                ('--loop-bounds', str(self.root / 'not-read.json'))):
                with self.subTest(strategy=strategy, flag=flag), self.assertRaisesRegex(RunError, 'lifetime strategy'):
                    verification_selection(self.options('--strategy', strategy, flag, value))

    def test_loop_configuration_uses_installed_bounds_validation(self):
        path = self.root / 'loops.json'
        path.write_text(json.dumps({'original-loop-id': 2}))
        options = self.options('--strategy', 'lifetime', '--loop-bounds', str(path))
        self.assertEqual(verification_strategy(options).loop_bounds, {'original-loop-id': 2})
        for value in (True, -1, 9, '2'):
            path.write_text(json.dumps({'original-loop-id': value}))
            with self.subTest(value=value), self.assertRaises(ValueError):
                verification_strategy(options)

    def test_dispatch_retains_complete_scope_and_exact_installed_collector(self):
        # Synthetic status tables exercise transport/exits, never proof validity.
        for status, selected_outcome, components, expected in (
                ('incomplete', 'unsupported', False, 1), ('unproved', 'unproved', True, 1),
                ('conditional', 'conditional', False, 1), ('incomplete', 'tool-error', False, 2)):
            with self.subTest(status=status):
                args = ['--strategy', 'lifetime', '--native-lifecycle-owner', self.owner,
                        '--builtin-target', self.builtin, '--selected-definition', self.target,
                        '--checked-target', 'c++23-dev=' + self.target]
                if components:
                    args.append('--source-components')
                options = self.options(*args)
                output = self.root / 'build' / (status + '-' + selected_outcome)
                run = Run(output, self.root, 'verify')
                inventory = {'kind': 'source-inventory', 'schema_version': 1,
                             'profiles': [{'id': 'c++23-dev', 'status': 'inventoried', 'functions': []}]}
                refusal = {'kind': 'source-contract-assessment' if components else 'checked-verification',
                           'schema_version': 1, 'status': status,
                           'profiles': [{'id': 'c++23-dev', 'status': 'checked', 'functions': [
                               {'target_id': self.target, 'outcome': selected_outcome, 'reason': 'unit-only status table'},
                               {'target_id': self.owner, 'outcome': 'unproved', 'reason': 'not selected'}]}]}
                def refuse(*arguments, **kwargs):
                    directory = arguments[4]
                    directory.mkdir()
                    for name in ('input-ir.json', 'input-contracts.json'):
                        (directory / name).write_text('{}')
                    self.assertIs(kwargs['strategy'].extension.evidence, kwargs['source_evidence'])
                    self.assertEqual(kwargs['source_evidence'].native_lifecycle_owners, (self.owner,))
                    self.assertEqual(kwargs['selected_definitions'], (self.target,))
                    self.assertEqual(kwargs['native_lifecycle_owners'], (self.owner,))
                    self.assertEqual(kwargs['checked_targets'], (('c++23-dev', self.target),))
                    return refusal
                name = 'assess_source_contracts' if components else 'verify'
                with patch('cpp_contracts.inventory.inventory', return_value=inventory) as captured, \
                        patch('cpp_contracts.contracts.lint', return_value={'status': 'passed'}), \
                        patch('cpp_contracts.verification.' + name, side_effect=refuse) as check:
                    self.assertEqual(run_verify(options, run), expected)
                    check.assert_called_once()
                    self.assertNotIn('checked_targets', captured.call_args.kwargs)
                    self.assertNotIn('selected_definitions', captured.call_args.kwargs)
                run.finish(expected)
                manifest, artifacts = load_run(output)
                self.assertEqual(artifacts['verification.json'], refusal)
                self.assertEqual(manifest['verification_request']['checked_targets'], [['c++23-dev', self.target]])

    def test_coverage_reparse_tool_error_has_distinct_cli_exit(self):
        from cpp_contracts.coverage.policy import digest
        baseline = {'schema_version': 1, 'kind': 'annotation-baseline'}
        baseline['baseline_fingerprint'] = digest(baseline)
        inventory = {'kind': 'source-inventory', 'schema_version': 1,
                     'profiles': [{'id': 'c++23-dev', 'status': 'inventoried', 'functions': []}],
                     'scope': {'whole_library_status': 'incomplete'}, 'profile_definitions': []}
        options = self.options()
        options.command = 'check-annotations'
        options.configuration = None
        options.base_revision = 'b' * 40
        options.baseline_path = 'contracts/baseline.json'
        for diagnostic, expected in [('tool-error', 2), ('stale-binding', 1)]:
            with self.subTest(diagnostic=diagnostic):
                run = Run(self.root / 'build' / diagnostic, self.root, 'check-annotations')
                failed = {'status': 'failed', 'diagnostics': [{'code': diagnostic, 'message': 'reparse failed'}]}
                # The policy's fresh lint distinguishes tool errors from stale annotations.
                with patch('cpp_contracts.inventory.inventory', return_value=inventory), \
                        patch('cpp_contracts.contracts.lint') as preflight, \
                        patch('cpp_contracts.coverage.policy.lint', return_value=failed) as lint, \
                        patch('cpp_contracts.cli.trusted_baseline', return_value=(baseline,
                            {'schema_version': 1, 'kind': 'ci-baseline'})):
                    self.assertEqual(run_source(options, run), expected)
                    preflight.assert_not_called()
                    lint.assert_called_once_with(inventory, library=options.library)
                run.finish(expected)
                _, artifacts = load_run(run.directory)
                self.assertEqual(artifacts['lint.json'], failed)
                self.assertEqual(artifacts['coverage.json']['diagnostics'], failed['diagnostics'])

    def test_selected_definition_is_rejected_with_evidence_store(self):
        store = self.root / 'evidence-store'
        with patch('cpp_contracts.inventory.inventory') as inventory, contextlib.redirect_stderr(io.StringIO()):
            code = main([*self.base, '--evidence-store', str(store), '--selected-definition', self.target])
        self.assertEqual(code, 2)
        inventory.assert_not_called()
        manifest, artifacts = load_run(self.root / 'build/result')
        self.assertEqual(manifest['state'], 'tool-error')
        self.assertIn('--selected-definition', manifest['diagnostic'])
        self.assertEqual(artifacts, {})

    def test_non_incremental_top_level_tool_error_returns_exit_2(self):
        options = self.options()
        output = self.root / 'build/top-tool-error'
        run = Run(output, self.root, 'verify')
        inventory = {'kind': 'source-inventory', 'schema_version': 1,
                     'profiles': [{'id': 'c++23-dev', 'status': 'inventoried', 'functions': []}]}
        tool_error_report = {'kind': 'checked-verification', 'schema_version': 1, 'status': 'tool-error',
                             'profiles': [{'id': 'c++23-dev', 'status': 'checked', 'functions': []}]}

        def fake_verify(*arguments, **_kwargs):
            directory = arguments[4]
            directory.mkdir()
            (directory / 'input-ir.json').write_text('{}')
            (directory / 'input-contracts.json').write_text('{}')
            return tool_error_report

        with patch('cpp_contracts.inventory.inventory', return_value=inventory), \
                patch('cpp_contracts.contracts.lint', return_value={'status': 'passed'}), \
                patch('cpp_contracts.verification.verify', side_effect=fake_verify):
            self.assertEqual(run_verify(options, run), 2)

    def test_verify_rust_checked_target_rejects_bad_profile_unknown_target_and_duplicates(self):
        manifest_path = self.root / 'Cargo.toml'
        manifest_path.write_text('[package]\nname = "demo"\nversion = "0.1.0"\n')
        unit = make_min_unit('rust')
        tid = unit['target_id']
        bundle = make_bundle(unit)
        bundle['profiles'].append({'id': 'rust-release', 'status': 'unexamined', 'units': [],
                                   'reason': 'not selected', 'configuration': {}, 'input_fingerprint': None})
        rust_base = [
            'verify-rust', '--manifest-path', str(manifest_path), '--package', 'demo',
            '--toolchain-lock', str(self.root / 'lock.json'),
            '--rattle-root', str(self.root / 'rattle'), '--antt', str(self.root / 'antt'),
            '--antt-core', str(self.root / 'core'), '--bazel', str(self.root / 'bazel'),
        ]
        bad_cases = [
            ('no-sep', 'require PROFILE=', ['--checked-target', 'rust-dev']),
            ('empty-target', 'require PROFILE=', ['--checked-target', 'rust-dev=']),
            ('unextracted-profile', 'is not extracted', ['--checked-target', 'rust-release=' + tid]),
            ('unknown-name', 'unknown Rust checked target', ['--checked-target', 'rust-dev=demo::missing']),
            ('duplicate-id', 'must be distinct', ['--checked-target', 'rust-dev=' + tid,
                                                  '--checked-target', 'rust-dev=' + unit['qualified_name']]),
        ]
        for label, diagnostic, extra in bad_cases:
            with self.subTest(case=label), \
                    patch('cpp_contracts.rust_frontend.extract_rust_shared_input', return_value=bundle) as extract, \
                    contextlib.redirect_stderr(io.StringIO()):
                out = self.root / 'build' / ('rust-' + label)
                self.assertEqual(main([*rust_base, '--output-directory', str(out), *extra]), 2)
                manifest, _ = load_run(out)
                self.assertEqual(manifest['state'], 'tool-error')
                self.assertIn(diagnostic, manifest['diagnostic'])
                extract.assert_called_once()
                self.assertFalse((out / 'proofs').exists())

    def test_replay_cli_rejects_missing_symlinked_and_unpaired_contracts(self):
        missing = self.root / 'missing-bundle.json'
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(['replay', '--bundle', str(missing)]), 2)

        real_file = self.root / 'real.json'
        real_file.write_text('{}')
        sym = self.root / 'sym.json'
        sym.symlink_to(real_file)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(['replay', '--bundle', str(sym)]), 2)

        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(['replay', '--bundle', str(real_file), '--fresh-contracts', str(real_file)]), 2)

    def test_verify_progress_premise_option_parses_repeated_values(self):
        opts = self.options('--strategy', 'async', '--progress-premise', 'fair-scheduler',
                            '--progress-premise', f'{self.target}=wakeup-delivered')
        self.assertEqual(opts.progress_premise, ['fair-scheduler', f'{self.target}=wakeup-delivered'])

    def test_coverage_gate_cli_parsing_and_fail_closed_input_errors(self):
        for cmd in ('coverage-gate', 'gate'):
            opts = parser().parse_args([
                cmd,
                '--coverage-manifest', str(self.root / 'cov.json'),
                '--replay-bundle', str(self.root / 'b1.json'),
                '--replay-bundle', str(self.root / 'b2.json'),
                '--clean-replay-bundle', str(self.root / 'c1.json'),
                '--profile-matrix', str(self.root / 'matrix.json'),
                '--boundary-registry', str(self.root / 'reg.json'),
                '--boundary-report', str(self.root / 'brep.json'),
                '--require-clean-equivalence',
                '--require-boundary-registry',
                '--require-unconditional-proved',
                '--write-json', str(self.root / 'out.json'),
                '--write-markdown', str(self.root / 'out.md'),
                '--format', 'markdown',
            ])
            self.assertEqual(opts.command, cmd)
            self.assertEqual(len(opts.replay_bundles), 2)
            self.assertEqual(len(opts.clean_replay_bundles), 1)
            self.assertTrue(opts.require_clean_equivalence)
            self.assertTrue(opts.require_boundary_registry)
            self.assertTrue(opts.require_unconditional_proved)
            self.assertEqual(opts.format, 'markdown')

        # Missing coverage manifest fails closed with exit 2
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(['coverage-gate', '--coverage-manifest', str(self.root / 'missing.json')]), 2)

        # Symlinked coverage manifest fails closed with exit 2
        real = self.root / 'real.json'
        real.write_text('{}')
        sym = self.root / 'sym.json'
        sym.symlink_to(real)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(['gate', '--coverage-manifest', str(sym)]), 2)


if __name__ == '__main__':
    unittest.main()
