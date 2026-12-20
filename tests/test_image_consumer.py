"""Consumer authorization, identity and cleanup checks without registry credentials."""

import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).parents[1] / 'scripts'
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location('image_consumer', SCRIPTS / 'check_toolchain_image.py')
consumer = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(consumer)


class ConsumerTests(unittest.TestCase):
    def environment(self):
        return {'GITHUB_REPOSITORY': consumer.REPOSITORY, 'GITHUB_ACTOR': 'dkropachev',
                'GITHUB_TRIGGERING_ACTOR': 'dkropachev', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                'GITHUB_REF': 'refs/heads/main', 'GITHUB_SHA': 'a' * 40, 'GITHUB_RUN_ID': '42',
                'GITHUB_RUN_ATTEMPT': '1', 'PACKAGE_TOKEN': 'fixture-secret',
                'GITHUB_WORKFLOW_REF': consumer.REPOSITORY + '/.github/workflows/' + consumer.WORKFLOW + '@refs/heads/main'}

    def test_dispatch_must_match_every_trusted_dimension(self):
        environment = self.environment()
        consumer.workflow_identity('a' * 40, environment)
        for key in environment.keys() - {'PACKAGE_TOKEN'}:
            with self.subTest(key=key), self.assertRaises(consumer.PublicationError):
                consumer.workflow_identity('a' * 40, {**environment, key: 'unexpected'})
        with self.assertRaises(consumer.PublicationError):
            consumer.workflow_identity('main', environment)

    def test_only_fixed_registry_full_manifest_digest_is_accepted(self):
        self.assertEqual(consumer.image_reference('sha256:' + 'b' * 64), consumer.DESTINATION + '@sha256:' + 'b' * 64)
        for value in ('latest', 'sha256:abc', 'evil.example/image@sha256:' + 'b' * 64, 'sha256:' + 'B' * 64):
            with self.subTest(value=value), self.assertRaises(consumer.PublicationError):
                consumer.image_reference(value)

    def test_pulled_config_manifest_and_platform_are_independent_checks(self):
        reference = consumer.image_reference('sha256:' + 'b' * 64)
        row = {'Id': consumer.IMAGE, 'RepoDigests': [reference], 'Os': 'linux', 'Architecture': 'amd64', 'Size': 123}
        consumer.validate_pulled([row], reference)
        for key, changed in [('Id', 'sha256:' + 'c' * 64), ('RepoDigests', []), ('Os', 'windows'), ('Architecture', 'arm64')]:
            with self.subTest(key=key), self.assertRaises(consumer.PublicationError):
                consumer.validate_pulled([{**row, key: changed}], reference)

    def test_owned_container_is_removed_by_full_id_foreign_is_preserved(self):
        nonce = 'consumer-fixture'
        row = {'Id': 'a' * 64, 'Name': '/' + nonce, 'Image': consumer.IMAGE,
               'Config': {'Labels': {consumer.OWNER_LABEL: nonce}}}
        for foreign in (False, True):
            actual = {**row, 'Image': 'other'} if foreign else row
            response = subprocess.CompletedProcess([], 0, stdout=json.dumps([actual]).encode())
            with self.subTest(foreign=foreign), patch.object(consumer.subprocess, 'run', return_value=response), \
                 patch.object(consumer, 'command') as command:
                if foreign:
                    with self.assertRaises(consumer.PublicationError):
                        consumer.cleanup_container(nonce, nonce)
                    command.assert_not_called()
                else:
                    consumer.cleanup_container(nonce, nonce)
                    command.assert_called_once_with(['docker', 'rm', '--force', 'a' * 64], timeout=30)

    def test_absence_requires_structured_success_auth_or_existing_fails(self):
        for diagnostic, listing, accepted in [(b'error: no such object: name', b'', True),
                                              (b'error: no such object: name', b'abc', False),
                                              (b'permission denied', b'', False)]:
            response = subprocess.CompletedProcess([], 1, stdout=b'', stderr=diagnostic)
            with self.subTest(diagnostic=diagnostic, listing=listing), \
                 patch.object(consumer.subprocess, 'run', return_value=response), \
                 patch.object(consumer, 'command', return_value=listing):
                if accepted:
                    consumer.cleanup_container('consumer-name', 'consumer-name')
                else:
                    with self.assertRaises(consumer.PublicationError):
                        consumer.cleanup_container('consumer-name', 'consumer-name')

    def exercise_check(self, directory, *, pull_error=False, create_error=False, preflight_error=False, cleanup_error=False):
        reference = consumer.image_reference('sha256:' + 'b' * 64)
        config_paths = []
        def command(args, **kwargs):
            self.assertNotIn('PACKAGE_TOKEN', os.environ)
            self.assertNotIn('fixture-secret', args)
            if args[:2] == ['docker', 'info']:
                return json.dumps(str(directory)).encode()
            if 'login' in args:
                self.assertEqual(kwargs['data'], b'fixture-secret\n')
                config_paths.append(Path(args[2]))
                return b''
            if 'pull' in args:
                if pull_error:
                    raise consumer.PublicationError('fixture pull denied')
                return b''
            if args[:3] == ['docker', 'image', 'inspect']:
                return json.dumps([{'Id': consumer.IMAGE, 'RepoDigests': [reference], 'Os': 'linux', 'Architecture': 'amd64', 'Size': 123}]).encode()
            if args[:2] == ['docker', 'create']:
                if create_error:
                    raise subprocess.TimeoutExpired('docker create', 60)
                return ('a' * 64).encode()
            if args[:2] == ['docker', 'start']:
                self.assertTrue(all(not p.exists() for p in config_paths))
                if preflight_error:
                    raise subprocess.TimeoutExpired('docker start', 240)
                return json.dumps({'status': 'passed', 'installed_lock_sha256': consumer.LOCK, 'artifacts': consumer.ARTIFACTS}).encode()
            self.fail('unexpected command: ' + args[0])
        from collections import namedtuple
        usage = namedtuple('usage', 'total used free')(10**12, 0, 10**12)
        cleanup = {'side_effect': consumer.PublicationError('fixture cleanup failed')} if cleanup_error else {}
        with patch.dict(os.environ, self.environment(), clear=True), patch.object(consumer, 'command', side_effect=command), \
             patch.object(consumer.shutil, 'disk_usage', return_value=usage), \
             patch.object(consumer, 'cleanup_container', **cleanup) as remove:
            if pull_error or create_error or preflight_error or cleanup_error:
                with self.assertRaises((consumer.PublicationError, subprocess.TimeoutExpired)):
                    consumer.check('sha256:' + 'b' * 64, 'a' * 40, directory / 'result')
            else:
                consumer.check('sha256:' + 'b' * 64, 'a' * 40, directory / 'result')
            self.assertEqual(remove.call_count, 0 if pull_error else 1)
        self.assertTrue(all(not p.exists() for p in config_paths))
        return json.loads((directory / 'result/consumer.json').read_text())

    def test_success_requires_authenticated_pull_preflight_and_cleanup(self):
        with tempfile.TemporaryDirectory() as temporary:
            result = self.exercise_check(Path(temporary))
            self.assertEqual((result['status'], result['cleanup_status']), ('verified', 'completed'))
            self.assertNotIn('fixture-secret', json.dumps(result))

    def test_pull_preflight_and_cleanup_failures_never_become_verified(self):
        for failure in ('pull_error', 'create_error', 'preflight_error', 'cleanup_error'):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as temporary:
                result = self.exercise_check(Path(temporary), **{failure: True})
                self.assertEqual(result['status'], 'tool-error')
                self.assertEqual(result['cleanup_status'], 'failed' if failure == 'cleanup_error' else 'completed')

    def test_insufficient_storage_stops_before_login_or_pull(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            from collections import namedtuple
            usage = namedtuple('usage', 'total used free')(100, 0, 100)
            with patch.dict(os.environ, self.environment(), clear=True), \
                 patch.object(consumer, 'command', return_value=json.dumps(str(directory)).encode()) as command, \
                 patch.object(consumer.shutil, 'disk_usage', return_value=usage):
                with self.assertRaisesRegex(consumer.PublicationError, 'insufficient Docker storage'):
                    consumer.check('sha256:' + 'b' * 64, 'a' * 40, directory / 'result')
                self.assertEqual(command.call_count, 1)
            result = json.loads((directory / 'result/consumer.json').read_text())
            self.assertEqual((result['status'], result['cleanup_status']), ('tool-error', 'completed'))


if __name__ == '__main__':
    unittest.main()
