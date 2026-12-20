#!/usr/bin/env python3
"""Check one immutable accepted image using a read-only workflow package token."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import uuid

from publish_toolchain import IMAGE, LOCK, REPOSITORY, PublicationError, command, require, save, sha256

DESTINATION = 'ghcr.io/dkropachev/cpp-contracts-toolchain'
WORKFLOW = 'check-accepted-toolchain.yml'
OWNER_LABEL = 'io.cpp-contracts.consumer'
REVISION = '3237c1496bb7566637d2bacf51c67d8c984d4e56'
MINIMUM_FREE_BYTES = 13_937_321_001 + 2 * 1024 ** 3
ARTIFACTS = {
    'clang++': '66ccf02b3e12df8800fde29bdc7990b898ac8279b29ad8c4b4da0d4477fd58a3',
    'python3': 'df5a95e6119c051c43ab78993af48f8a53c54a25a475dacd1428c322251eb8b0',
    'rattle': 'f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0',
    'antt': '4e11af369bb9b477651b735fb3814a6b139c52c06e2ff9f8d71ae47e4121b6d7',
    'antt-core': '6db1113308bc074a14faa4c76b09117190e138f28c86223f8a1f6a72a5c7c891',
    'bazel': '7f775b54bbec487efaf0f49ccda1d2ed02cd34f582edfdd6aeeec76e39ef585c',
}


def workflow_identity(revision, environment):
    require(re.fullmatch(r'[0-9a-f]{40}', revision), 'revision must be a full merged commit SHA')
    required = {'GITHUB_REPOSITORY': REPOSITORY, 'GITHUB_ACTOR': 'dkropachev',
                'GITHUB_TRIGGERING_ACTOR': 'dkropachev', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                'GITHUB_REF': 'refs/heads/main', 'GITHUB_SHA': revision,
                'GITHUB_WORKFLOW_REF': REPOSITORY + '/.github/workflows/' + WORKFLOW + '@refs/heads/main'}
    require(all(environment.get(k) == v for k, v in required.items()), 'consumer does not match reviewed main dispatch')
    require(environment.get('GITHUB_RUN_ID', '').isdigit() and environment.get('GITHUB_RUN_ATTEMPT', '').isdigit(),
            'consumer run identity missing')
    return {key: environment[key] for key in (*required, 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT')}


def image_reference(digest):
    require(re.fullmatch(r'sha256:[0-9a-f]{64}', digest), 'manifest digest must be a full sha256 identity')
    return DESTINATION + '@' + digest


def validate_pulled(rows, reference):
    require(isinstance(rows, list) and len(rows) == 1 and rows[0]['Id'] == IMAGE,
            'pulled config differs from accepted image')
    require(reference in rows[0].get('RepoDigests', []) and rows[0].get('Os') == 'linux'
            and rows[0].get('Architecture') == 'amd64', 'pulled manifest/platform differs')
    return {'config': rows[0]['Id'], 'manifest': reference, 'size_bytes': rows[0]['Size']}


def probe():
    require(sha256('/opt/cpp-contracts/toolchain.lock.json') == LOCK, 'installed lock differs')
    observed = {name: sha256(shutil.which(name)) for name in ARTIFACTS}
    require(observed == ARTIFACTS, 'accepted tool binary identity differs')
    revision = command(['git', '-c', 'safe.directory=/opt/rattle', '-C', '/opt/rattle', 'rev-parse', 'HEAD']).decode().strip()
    require(revision == REVISION, 'installed Rattle source differs')
    checks = []
    for args, expected, marker in [(['clang++', '--version'], 0, b'clang version 22.1.8 '),
                                   (['python3', '--version'], 0, b'Python 3.14.8'),
                                   (['bazel', '--version'], 0, b'bazel 9.3.1'),
                                   (['rattle', '--help'], 0, b'usage: rattle '),
                                   (['antt', '--help'], 0, b'usage: antt '),
                                   (['antt-core', '--help'], 2, b'antt-core: usage:')]:
        result = subprocess.run(args, capture_output=True, timeout=30)
        require(result.returncode == expected and marker in result.stdout + result.stderr, 'runtime preflight failed: ' + args[0])
        checks.append({'command': args, 'exit_code': result.returncode, 'expected_exit_code': expected})
    command(['clang++', '-std=c++23', '-x', 'c++', '-fsyntax-only', '-'], data=b'int identity(int n) { return n; }\n', timeout=30)
    return {'status': 'passed', 'installed_lock_sha256': LOCK, 'rattle_revision': revision,
            'artifacts': observed, 'runtime_checks': checks, 'cxx23_syntax': 'passed',
            'scope': 'consumer identity/runtime preflight; no source-linked proof verdict'}


def cleanup_container(name, nonce):
    result = subprocess.run(['docker', 'inspect', name], capture_output=True, timeout=30)
    if result.returncode:
        diagnostic = result.stderr.lower()
        require(b'no such object:' in diagnostic or b'no such container:' in diagnostic, 'consumer container inspection unresolved')
        remaining = command(['docker', 'ps', '--all', '--no-trunc', '--filter', 'name=^/' + name + '$',
                             '--format', '{{.ID}}'], timeout=30).strip()
        require(not remaining, 'consumer container absence unresolved')
        return
    rows = json.loads(result.stdout)
    require(len(rows) == 1 and rows[0]['Name'] == '/' + name
            and rows[0]['Config'].get('Labels', {}).get(OWNER_LABEL) == nonce
            and rows[0]['Image'] == IMAGE and re.fullmatch(r'[0-9a-f]{64}', rows[0]['Id']),
            'consumer container ownership differs')
    command(['docker', 'rm', '--force', rows[0]['Id']], timeout=30)


def check(digest, revision, output):
    identity = workflow_identity(revision, os.environ)
    reference = image_reference(digest)
    output = output.resolve()
    output.mkdir(parents=True, mode=0o700)
    require(not any(output.iterdir()), 'consumer output must be new and empty')
    nonce = 'consumer-' + uuid.uuid4().hex
    state = {'schema_version': 1, 'kind': 'accepted-image-consumer', 'status': 'running',
             'workflow': identity, 'image': reference, 'expected_config': IMAGE,
             'nonce': nonce, 'helper_sha256': sha256(__file__),
             'shared_helper_sha256': sha256(Path(__file__).with_name('publish_toolchain.py')),
             'declared_permissions': {'contents': 'read', 'packages': 'read'},
             'limits': ['same-repository package read only', 'no full verification or Seastar-fork access claim']}
    path = output / 'consumer.json'
    save(path, state)
    package_token = os.environ.pop('PACKAGE_TOKEN', '')
    created_attempted = False
    try:
        require(package_token, 'workflow package token missing')
        root_directory = json.loads(command(['docker', 'info', '--format', '{{json .DockerRootDir}}']))
        free = shutil.disk_usage(root_directory).free
        state['disk'] = {'available_bytes': free, 'required_bytes': MINIMUM_FREE_BYTES}
        save(path, state)
        require(free >= MINIMUM_FREE_BYTES, 'insufficient Docker storage for accepted image plus 2GiB headroom')
        with tempfile.TemporaryDirectory(prefix='consumer-auth-', dir=os.environ.get('RUNNER_TEMP')) as temporary:
            config = ['docker', '--config', temporary]
            command([*config, 'login', 'ghcr.io', '--username', 'dkropachev', '--password-stdin'],
                    data=(package_token + '\n').encode(), timeout=60)
            package_token = None
            command([*config, 'pull', reference], timeout=1200)
            state['pulled'] = validate_pulled(json.loads(command(['docker', 'image', 'inspect', reference])), reference)
            state['authenticated_pull'] = 'passed'
            save(path, state)
        scripts = Path(__file__).resolve().parent
        created_attempted = True
        cid = command(['docker', 'create', '--name', nonce, '--label', OWNER_LABEL + '=' + nonce,
                       '--network', 'none', '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges',
                       '--cpus', '2', '--memory', '4g', '--pids-limit', '256', '--user', str(os.getuid()) + ':' + str(os.getgid()),
                       '--workdir', '/tmp', '--env', 'HOME=/tmp', '--env', 'PYTHONDONTWRITEBYTECODE=1',
                       '--mount', 'type=bind,src=' + str(scripts) + ',dst=/consumer,readonly',
                       reference, 'python3', '/consumer/check_toolchain_image.py', '_probe']).decode().strip()
        require(re.fullmatch(r'[0-9a-f]{64}', cid), 'invalid consumer container ID')
        state['container_id'] = cid
        save(path, state)
        state['preflight'] = json.loads(command(['docker', 'start', '--attach', cid], timeout=240))
        require(isinstance(state['preflight'], dict) and state['preflight'].get('status') == 'passed'
                and state['preflight']['installed_lock_sha256'] == LOCK
                and state['preflight']['artifacts'] == ARTIFACTS, 'consumer preflight did not pass')
        state['status'] = 'verified'
    except BaseException as error:
        state['status'] = 'tool-error'
        state['error'] = type(error).__name__ + ': ' + str(error)
        raise
    finally:
        package_token = None
        try:
            if created_attempted:
                cleanup_container(nonce, nonce)
            state['cleanup_status'] = 'completed'
        except BaseException as error:
            state['cleanup_status'] = 'failed'
            state['status'] = 'tool-error'
            state['cleanup_error'] = type(error).__name__ + ': ' + str(error)
            raise
        finally:
            save(path, state)
    print(str(path))


def main():
    os.umask(0o077)
    def interrupted(signum, frame):
        raise KeyboardInterrupt('consumer interrupted')
    signal.signal(signal.SIGTERM, interrupted)
    if sys.argv[1:] == ['_probe']:
        print(json.dumps(probe()))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest-digest', required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--output-directory', required=True, type=Path)
    args = parser.parse_args()
    check(args.manifest_digest, args.revision, args.output_directory)


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        print('consumer check failed: ' + type(error).__name__ + ': ' + str(error), file=sys.stderr)
        raise SystemExit(2)
