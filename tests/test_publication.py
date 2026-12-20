"""Publication identity and ownership failures must fail closed without a live runner."""

import hashlib
import importlib.util
import io
import json
import os
import sys
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location('publication', Path(__file__).parents[1] / 'scripts/publish_toolchain.py')
publication = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(publication)


class PublicationTests(unittest.TestCase):
    def setUp(self):
        # Existing lifecycle tests isolate Docker discovery from GitHub mocks.
        self.discovery = patch.object(publication, 'discover_container', return_value='')
        self.discovery.start()
        self.addCleanup(self.discovery.stop)

    def test_container_discovery_requires_one_exact_label_match(self):
        self.discovery.stop()
        nonce = 'publication-' + 'b' * 32
        with patch.object(publication, 'command', return_value=('a' * 64 + '\n').encode()) as command:
            self.assertEqual(publication.discover_container(nonce), 'a' * 64)
            self.assertEqual(command.call_args.args[0], ['docker', 'ps', '--all', '--no-trunc', '--filter',
                             'label=' + publication.OWNER_LABEL + '=' + nonce, '--format', '{{.ID}}'])
        with patch.object(publication, 'command', return_value=b'a\nb\n'):
            with self.assertRaisesRegex(publication.PublicationError, 'ambiguous'):
                publication.discover_container(nonce)

    def test_cleanup_recovers_missing_or_empty_cid_and_rechecks_ownership(self):
        for empty in (False, True):
            for owner_matches in (False, True):
                with self.subTest(empty=empty, owner_matches=owner_matches), tempfile.TemporaryDirectory() as temporary:
                    directory = Path(temporary)
                    if empty:
                        (directory / 'cid').touch()
                    nonce = 'publication-' + 'b' * 32
                    info = {'Id': 'a' * 64, 'Config': {'Labels': {publication.OWNER_LABEL: nonce if owner_matches else 'foreign'}}}
                    response = subprocess.CompletedProcess([], 0, stdout=json.dumps([info]).encode())
                    with patch.object(publication, 'discover_container', return_value='a' * 64), \
                         patch.object(publication.subprocess, 'run', return_value=response), \
                         patch.object(publication, 'command') as command, patch.object(publication, 'api_pages', return_value=[]):
                        if owner_matches:
                            publication.cleanup(directory, {'nonce': nonce})
                            command.assert_called_once_with(['docker', 'rm', '--force', 'a' * 64], timeout=45)
                        else:
                            with self.assertRaises(publication.PublicationError):
                                publication.cleanup(directory, {'nonce': nonce})
                            command.assert_not_called()
                    self.assertEqual((directory / 'cid').read_text().strip(), 'a' * 64)

    def test_rejected_listener_group_cannot_continue_conditional_steps(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            rejected, continued = directory / 'rejected', directory / 'continued'
            program = ('import os,signal; from pathlib import Path; '
                       + 'Path(' + repr(str(rejected)) + ').touch(); '
                       + 'os.killpg(os.getpgrp(),signal.SIGSTOP); '
                       + 'Path(' + repr(str(continued)) + ').touch()')
            with self.assertRaisesRegex(publication.PublicationError, 'guard rejected'):
                publication.supervise_listener([sys.executable, '-c', program], os.environ.copy(), rejected, timeout=5)
            self.assertFalse(continued.exists())

    def test_guard_marker_failure_still_stops_group_under_runner_shells(self):
        guard = Path(__file__).parents[1] / 'environment/publication/guard.sh'
        helper = Path(__file__).parents[1] / 'scripts/publish_toolchain.py'
        for shell in (['/bin/sh', '-e'], ['/bin/bash', '--noprofile', '--norc', '-e', '-o', 'pipefail']):
            with self.subTest(shell=shell), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                marker = directory / 'cannot-write-marker'
                marker.mkdir()  # Redirection fails even for a privileged test user.
                continued = directory / 'continued'
                script = directory / 'guard.sh'
                script.write_text(guard.read_text().replace('/publication/publish_toolchain.py', str(helper))
                                  .replace('/tmp/publication-guard-rejected', str(marker)))
                # No expected dispatch exists: validation must fail. The outer
                # shell models a later always() step after the hook returns.
                args = ['/bin/sh', '-c', '"$@"; touch "' + str(continued) + '"', 'probe', *shell, str(script)]
                with self.assertRaisesRegex(publication.PublicationError, 'deadline exceeded'):
                    publication.supervise_listener(args, os.environ.copy(), directory / 'unwritten-marker', timeout=0.5)
                self.assertFalse(continued.exists())

    def test_official_runner_identity_accepts_actual_utf8_bom_format(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / '.runner'
            # Same BOM-prefixed JSON encoding produced by official runner2.338.2
            # after successful registration in actual attempt50642640128.
            path.write_bytes(b'\xef\xbb\xbf' + json.dumps({'agentId': 123, 'agentName': 'publication-fixture'}).encode())
            self.assertEqual(publication.runner_identity(path), {'id': 123, 'name': 'publication-fixture'})
            with self.assertRaises(json.JSONDecodeError):
                publication.load(path)  # Own receipt format is unchanged.
            path.write_text('[]')
            with self.assertRaisesRegex(publication.PublicationError, 'official runner identity'):
                publication.runner_identity(path)

    def test_repeated_container_cleanup_confirms_structured_absence(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cid = 'a' * 64
            (directory / 'cid').write_text(cid)
            response = subprocess.CompletedProcess([], 1, stdout=b'', stderr=('error: no such object: ' + cid).encode())
            with patch.object(publication.subprocess, 'run', return_value=response), \
                 patch.object(publication, 'command', return_value=b'') as command, \
                 patch.object(publication, 'api_pages', return_value=[]):
                state = {'nonce': 'publication-fixture'}
                publication.cleanup(directory, state)
                self.assertEqual(state['cleanup_status'], 'completed')
                command.assert_called_once_with(['docker', 'ps', '--all', '--no-trunc', '--filter',
                                                 'id=' + cid, '--format', '{{.ID}}'], timeout=30)

    def test_unresolved_container_inspection_never_reports_cleanup_success(self):
        for error in (b'permission denied', b'Cannot connect to Docker daemon', b'error: no such object: aaa'):
            for listed in (b'a' * 64 + b'\n', b'a\nb\n', publication.PublicationError('list failed')):
                with self.subTest(error=error, listed=listed), tempfile.TemporaryDirectory() as temporary:
                    directory = Path(temporary)
                    (directory / 'cid').write_text('a' * 64)
                    response = subprocess.CompletedProcess([], 1, stdout=b'', stderr=error)
                    listing = {'side_effect': listed} if isinstance(listed, Exception) else {'return_value': listed}
                    with patch.object(publication.subprocess, 'run', return_value=response), \
                         patch.object(publication, 'command', **listing) as command, \
                         patch.object(publication, 'api_pages', return_value=[]):
                        state = {'nonce': 'publication-fixture'}
                        with self.assertRaisesRegex(publication.PublicationError, 'cleanup incomplete'):
                            publication.cleanup(directory, state)
                        self.assertEqual(state['cleanup_status'], 'failed')
                        self.assertTrue(all(call.args[0][1] != 'rm' for call in command.call_args_list))

    def test_daemon_and_auth_inspection_errors_are_not_absence(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'cid').write_text('a' * 64)
            for diagnostic in (b'permission denied', b'Cannot connect to the Docker daemon'):
                response = subprocess.CompletedProcess([], 1, stdout=b'', stderr=diagnostic)
                with patch.object(publication.subprocess, 'run', return_value=response), \
                     patch.object(publication, 'command', return_value=b'') as command, \
                     patch.object(publication, 'api_pages', return_value=[]):
                    state = {'nonce': 'publication-fixture'}
                    with self.assertRaises(publication.PublicationError):
                        publication.cleanup(directory, state)
                    self.assertEqual(state['cleanup_status'], 'failed')
                    command.assert_not_called()

    def test_failed_workflow_is_reported_before_missing_receipt(self):
        with tempfile.TemporaryDirectory() as temporary:
            state = {'nonce': 'publication-fixture', 'revision': 'a' * 40, 'ref': 'refs/tags/reviewed',
                     'run_id': 42, 'accepted_image': {'config': publication.IMAGE}, 'archive_sha256': 'archive'}
            run = {**self.dispatch(state), 'status': 'completed', 'conclusion': 'failure'}
            with patch.object(publication, 'api', return_value=run):
                with self.assertRaisesRegex(publication.PublicationError, 'workflow ended with failure'):
                    publication.publication_result(Path(temporary), state)
            self.assertEqual(state['workflow_conclusion'], 'failure')

    def test_successful_workflow_still_requires_matching_receipt(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            state = {'nonce': 'publication-fixture', 'revision': 'a' * 40, 'ref': 'refs/tags/reviewed',
                     'run_id': 42, 'accepted_image': {'config': publication.IMAGE}, 'archive_sha256': 'archive'}
            run = {**self.dispatch(state), 'status': 'completed', 'conclusion': 'success'}
            with patch.object(publication, 'api', return_value=run):
                with self.assertRaisesRegex(publication.PublicationError, 'no verified publication receipt'):
                    publication.publication_result(directory, state)
                (directory / 'receipts').mkdir()
                receipt = {'status': 'verified', 'accepted_image': state['accepted_image'], 'archive_sha256': 'archive',
                           'run_id': 41, 'immutable_image': 'fixture-image'}
                publication.save(directory / 'receipts/publication.json', receipt)
                with self.assertRaisesRegex(publication.PublicationError, 'matching verified evidence'):
                    publication.publication_result(directory, state)
                receipt['run_id'] = 42
                publication.save(directory / 'receipts/publication.json', receipt)
                self.assertEqual(publication.publication_result(directory, state), 'fixture-image')

    def test_controller_failed_job_persists_failure_and_still_cleans_up(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            helper_bytes, workflow_bytes = b'fixture-helper', b'fixture-workflow'
            helper_hash = hashlib.sha256(helper_bytes).hexdigest()
            state = {'status': 'prepared', 'helper_sha256': helper_hash, 'archive_sha256': 'archive',
                     'workflow_sha256': hashlib.sha256(workflow_bytes).hexdigest(),
                     'accepted_image': {'config': publication.IMAGE}, 'runner_image': 'fixture-runner'}
            publication.save(directory / 'state.json', state)
            nonce = 'publication-fixture'
            def api(endpoint, **kwargs):
                if endpoint == 'repos/' + publication.REPOSITORY:
                    return {'default_branch': 'main', 'permissions': {'admin': True}}
                if endpoint.endswith('/jobs'):
                    return {'jobs': [{'name': 'publish', 'labels': [nonce]}]}
                if endpoint.endswith('/registration-token'):
                    return {'token': 'fixture-secret'}
                if endpoint.endswith('/runs/42'):
                    return {'status': 'completed', 'conclusion': 'failure'}
                if '/actions/workflows/' in endpoint and kwargs.get('method', 'GET') == 'GET':
                    return {'state': 'active', 'path': '.github/workflows/' + publication.WORKFLOW}
            def command(args, **kwargs):
                if 'show' in args:
                    return helper_bytes if args[-1].endswith('.py') else workflow_bytes
                return b''
            missing_ref = subprocess.CompletedProcess([], 1, stdout=b'', stderr=b'HTTP 404')
            with patch.object(publication, 'sha256', side_effect=lambda path: helper_hash if str(path).endswith('.py') else 'archive'), \
                 patch.object(publication, 'archive_identity', return_value=state['accepted_image']), \
                 patch.object(publication, 'api', side_effect=api), patch.object(publication, 'command', side_effect=command), \
                 patch.object(publication.subprocess, 'run', return_value=missing_ref), \
                 patch.object(publication.uuid, 'uuid4') as uuid, \
                 patch.object(publication, 'discover_run', return_value={'id': 42}), \
                 patch.object(publication, 'verify_run'), patch.object(publication, 'listen', return_value=None), \
                 patch.object(publication, 'cleanup') as cleanup:
                uuid.return_value.hex = 'fixture'
                with self.assertRaisesRegex(publication.PublicationError, 'workflow ended with failure'):
                    publication.run_publication(directory, 'a' * 40)
                cleanup.assert_called_once()
            actual = publication.load(directory / 'state.json')
            self.assertEqual((actual['status'], actual['workflow_conclusion']), ('failed', 'failure'))
            self.assertEqual(actual['failure']['kind'], 'PublicationError')
            self.assertNotIn('fixture-secret', json.dumps(actual))

    def test_installed_lock_and_later_whiteout_are_checked(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'image.tar'
            def layer(name, content):
                stream = io.BytesIO()
                with tarfile.open(fileobj=stream, mode='w') as archive:
                    entry = tarfile.TarInfo(name)
                    entry.size = len(content)
                    archive.addfile(entry, io.BytesIO(content))
                return stream.getvalue()
            lock = b'locked toolchain'
            layers = [layer('opt/cpp-contracts/toolchain.lock.json', lock)]
            def write():
                config = json.dumps({'os': 'linux', 'architecture': 'amd64', 'rootfs': {
                    'diff_ids': ['sha256:' + hashlib.sha256(item).hexdigest() for item in layers]}}).encode()
                entries = {'config.json': config, **{str(i) + '.tar': data for i, data in enumerate(layers)}}
                entries['manifest.json'] = json.dumps([{'Config': 'config.json', 'Layers': [str(i) + '.tar' for i in range(len(layers))]}]).encode()
                with tarfile.open(path, 'w') as archive:
                    for name, data in entries.items():
                        entry = tarfile.TarInfo(name)
                        entry.size = len(data)
                        archive.addfile(entry, io.BytesIO(data))
                return 'sha256:' + hashlib.sha256(config).hexdigest()
            expected = write()
            lock_hash = hashlib.sha256(lock).hexdigest()
            self.assertEqual(publication.archive_identity(path, expected=expected, expected_lock=lock_hash)['lock_sha256'], lock_hash)
            layers.append(layer('opt/cpp-contracts/.wh.toolchain.lock.json', b''))
            with self.assertRaisesRegex(publication.PublicationError, 'installed archive lock differs'):
                publication.archive_identity(path, expected=write(), expected_lock=lock_hash)

    def test_archive_checks_actual_config_and_each_layer(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'image.tar'
            layer = b'actual uncompressed layer bytes'
            config = json.dumps({'os': 'linux', 'architecture': 'amd64', 'rootfs': {
                'diff_ids': ['sha256:' + hashlib.sha256(layer).hexdigest()]}}).encode()
            expected = 'sha256:' + hashlib.sha256(config).hexdigest()
            def write(layer_bytes):
                with tarfile.open(path, 'w') as archive:
                    for name, data in [('manifest.json', json.dumps([{'Config': 'config.json', 'Layers': ['layer.tar']}]).encode()),
                                       ('config.json', config), ('layer.tar', layer_bytes)]:
                        info = tarfile.TarInfo(name)
                        info.size = len(data)
                        archive.addfile(info, io.BytesIO(data))
            write(layer)
            self.assertEqual(publication.archive_identity(path, expected=expected, expected_lock=None)['config'], expected)
            with self.assertRaises(publication.PublicationError):
                publication.archive_identity(path)
            write(b'changed content')
            with self.assertRaisesRegex(publication.PublicationError, 'layer differs'):
                publication.archive_identity(path, expected=expected, expected_lock=None)

    def test_prejob_guard_rejects_each_wrong_dispatch_dimension(self):
        state = {'revision': 'a' * 40, 'ref': 'refs/tags/reviewed', 'run_id': 42}
        environment = {'GITHUB_REPOSITORY': publication.REPOSITORY, 'GITHUB_ACTOR': 'dkropachev',
                       'GITHUB_TRIGGERING_ACTOR': 'dkropachev', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                       'GITHUB_SHA': state['revision'], 'GITHUB_REF': state['ref'], 'GITHUB_RUN_ID': '42',
                       'GITHUB_WORKFLOW_REF': publication.REPOSITORY + '/.github/workflows/' + publication.WORKFLOW + '@' + state['ref']}
        publication.guard(state, environment)
        for key in environment:
            with self.subTest(key=key), self.assertRaises(publication.PublicationError):
                publication.guard(state, {**environment, key: 'unexpected'})

    def test_cleanup_never_removes_a_foreign_container(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'cid').write_text('a' * 64)
            state = {'nonce': 'publication-' + 'b' * 32}
            foreign = {'Id': 'a' * 64, 'Config': {'Labels': {publication.OWNER_LABEL: 'somebody-else'}}}
            result = subprocess.CompletedProcess([], 0, stdout=json.dumps([foreign]).encode(), stderr=b'')
            with patch.object(publication.subprocess, 'run', return_value=result), \
                 patch.object(publication, 'command') as mutate, \
                 patch.object(publication, 'api_pages', return_value=[]):
                with self.assertRaises(publication.PublicationError):
                    publication.cleanup(directory, state)
                mutate.assert_not_called()
            self.assertEqual(json.loads((directory / 'state.json').read_text())['cleanup_status'], 'failed')

    def test_cleanup_only_deletes_the_exact_receipted_runner(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'receipts').mkdir()
            nonce = 'publication-' + 'b' * 32
            publication.save(directory / 'receipts/runner.json', {'id': 123, 'name': nonce})
            response = subprocess.CompletedProcess([], 0, stdout=json.dumps({'name': nonce, 'labels': [{'name': nonce}]}).encode())
            with patch.object(publication.subprocess, 'run', return_value=response), patch.object(publication, 'api') as api:
                publication.cleanup(directory, {'nonce': nonce})
                api.assert_called_once_with('repos/' + publication.REPOSITORY + '/actions/runners/123', method='DELETE')

    def test_cleanup_rejects_changed_runner_owner(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'receipts').mkdir()
            nonce = 'publication-' + 'b' * 32
            publication.save(directory / 'receipts/runner.json', {'id': 123, 'name': nonce})
            response = subprocess.CompletedProcess([], 0, stdout=json.dumps({'name': 'different', 'labels': [{'name': nonce}]}).encode())
            with patch.object(publication.subprocess, 'run', return_value=response), patch.object(publication, 'api') as api:
                with self.assertRaises(publication.PublicationError):
                    publication.cleanup(directory, {'nonce': nonce})
                api.assert_not_called()

    def test_failure_cleanup_cancels_only_the_matching_dispatch(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            state = {'nonce': 'publication-' + 'b' * 32, 'revision': 'a' * 40, 'run_id': 42, 'status': 'running', 'ref': 'refs/tags/reviewed'}
            run = {'event': 'workflow_dispatch', 'head_sha': state['revision'], 'display_title': state['nonce'],
                   'actor': {'login': 'dkropachev'}, 'repository': {'full_name': publication.REPOSITORY},
                   'path': '.github/workflows/' + publication.WORKFLOW, 'status': 'queued', 'head_branch': 'reviewed'}
            with patch.object(publication, 'api', side_effect=[run, None]) as api, patch.object(publication, 'api_pages', return_value=[]):
                publication.cleanup(directory, state)
                self.assertEqual(api.call_args_list[1].kwargs, {'method': 'POST'})
                self.assertTrue(api.call_args_list[1].args[0].endswith('/42/cancel'))
            with patch.object(publication, 'api', side_effect=[{**run, 'head_sha': 'c' * 40}]) as api, patch.object(publication, 'api_pages', return_value=[]):
                with self.assertRaises(publication.PublicationError):
                    publication.cleanup(directory, state)
                self.assertTrue(all(call.kwargs.get('method') != 'POST' for call in api.call_args_list))

    def test_subprocess_diagnostics_do_not_echo_registration_credentials(self):
        response = subprocess.CompletedProcess([], 1, stdout=b'secret-registration-response')
        with patch.object(publication.subprocess, 'run', return_value=response):
            with self.assertRaises(publication.PublicationError) as error:
                publication.command(['gh', 'api', 'registration-token'])
        self.assertNotIn('secret-registration-response', str(error.exception))

    def test_listener_startup_timeout_kills_its_owned_client(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'cid').write_text('a' * 64)
            from unittest.mock import MagicMock
            child = MagicMock()
            child.poll.return_value = None
            state = {'run_id': 42, 'nonce': 'publication-' + 'b' * 32}
            with patch.object(publication.subprocess, 'Popen', return_value=child), \
                 patch.object(publication, 'api', return_value={'jobs': [{'labels': [state['nonce']], 'status': 'queued'}]}), \
                 patch.object(publication.time, 'monotonic', side_effect=[0, 301]):
                with self.assertRaisesRegex(publication.PublicationError, 'startup deadline'):
                    publication.listen(directory, state, 'registration-secret')
                child.kill.assert_called_once_with()
                child.wait.assert_called_once_with(timeout=30)

    def dispatch(self, state):
        return {'id': 42, 'event': 'workflow_dispatch', 'head_sha': state['revision'],
                'head_branch': state['ref'].removeprefix('refs/tags/'), 'display_title': state['nonce'],
                'actor': {'login': 'dkropachev'}, 'repository': {'full_name': publication.REPOSITORY},
                'path': '.github/workflows/' + publication.WORKFLOW, 'status': 'queued'}

    def test_queued_run_rejects_wrong_ref_before_registration(self):
        state = {'nonce': 'publication-' + 'b' * 32, 'revision': 'a' * 40, 'ref': 'refs/tags/reviewed'}
        run = self.dispatch(state)
        publication.verify_run(run, state)
        with self.assertRaises(publication.PublicationError):
            publication.verify_run({**run, 'head_branch': 'another-ref'}, state)

    def test_cleanup_discovers_dispatch_accepted_before_run_id_save(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            state = {'nonce': 'publication-' + 'b' * 32, 'revision': 'a' * 40, 'ref': 'refs/tags/reviewed',
                     'status': 'dispatching', 'dispatch_requested': True}
            run = self.dispatch(state)
            with patch.object(publication, 'api_pages', side_effect=[[run], []]), \
                 patch.object(publication, 'api', side_effect=[run, None]) as api:
                publication.cleanup(directory, state)
                self.assertEqual(state['run_id'], 42)
                self.assertTrue(api.call_args_list[1].args[0].endswith('/42/cancel'))
            self.assertEqual(publication.load(directory / 'state.json')['cleanup_status'], 'completed')

    def test_unresolved_dispatch_does_not_claim_completed_cleanup(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            state = {'nonce': 'publication-' + 'b' * 32, 'revision': 'a' * 40, 'ref': 'refs/tags/reviewed',
                     'status': 'dispatching', 'dispatch_requested': True}
            with patch.object(publication, 'api_pages', return_value=[]), \
                 patch.object(publication.time, 'monotonic', side_effect=[0, 121]):
                with self.assertRaises(publication.PublicationError):
                    publication.cleanup(directory, state)
            self.assertEqual(publication.load(directory / 'state.json')['cleanup_status'], 'failed')

    def test_fallback_runner_recovery_reads_every_api_page(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            nonce = 'publication-' + 'b' * 32
            owned = {'id': 123, 'name': nonce, 'labels': [{'name': nonce}]}
            first = [{'id': i, 'name': 'other-' + str(i), 'labels': []} for i in range(100)]
            pages = json.dumps([{'runners': first}, {'runners': [owned]}]).encode()
            response = subprocess.CompletedProcess([], 0, stdout=json.dumps(owned).encode())
            with patch.object(publication, 'command', return_value=pages) as command, \
                 patch.object(publication.subprocess, 'run', return_value=response), patch.object(publication, 'api') as api:
                publication.cleanup(directory, {'nonce': nonce})
                self.assertIn('--paginate', command.call_args.args[0])
                self.assertIn('--slurp', command.call_args.args[0])
                api.assert_called_once_with('repos/' + publication.REPOSITORY + '/actions/runners/123', method='DELETE')


if __name__ == '__main__':
    unittest.main()
