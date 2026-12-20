#!/usr/bin/env python3
"""Publish only the accepted toolchain using one isolated, ephemeral runner."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = 'dkropachev/cpp-contracts'
WORKFLOW = 'publish-accepted-toolchain.yml'
IMAGE = 'sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d'
LOCK = '3dc01e39609ed624352dac6c73b427b646636acd61dcd4ef2fc2196e701ea2e9'
DESTINATION = 'ghcr.io/dkropachev/cpp-contracts-toolchain'
OWNER_LABEL = 'io.cpp-contracts.publication'
RUNNER_VERSION = '2.338.2'
RUNNER_SHA = 'baebf204307bac6193480852732f0aba2ae97b6c5597c244f4d5558390147c40'
SHA = re.compile(r'[0-9a-f]{40}')
DIGEST = re.compile(r'sha256:[0-9a-f]{64}')
COPY_TIMEOUT = 5400
LISTENER_TIMEOUT = 12000


class PublicationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise PublicationError(message)


def command(args, *, timeout=60, data=None, env=None, output=None):
    result = subprocess.run(args, input=data, env=env, stdout=output or subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout)
    # Do not echo command output on failure: registration responses can contain
    # credentials. The private local runner log is retained for diagnosis.
    require(result.returncode == 0, 'command failed: ' + args[0])
    return result.stdout


def api(endpoint, *, method='GET', data=None):
    args = ['gh', 'api', '--method', method, endpoint]
    if data is not None:
        args += ['--input', '-']
    result = command(args, data=json.dumps(data).encode() if data is not None else None)
    return json.loads(result) if result.strip() else None


def api_pages(endpoint, field):
    pages = json.loads(command(['gh', 'api', '--paginate', '--slurp', endpoint]))
    require(isinstance(pages, list) and all(isinstance(page, dict) and isinstance(page.get(field), list)
                                          for page in pages), 'invalid paginated GitHub response')
    return [row for page in pages for row in page[field]]


def sha256(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, value):
    path = Path(path)
    with tempfile.NamedTemporaryFile(mode='w', dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    try:
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def load(path):
    value = json.loads(Path(path).read_text())
    require(isinstance(value, dict), 'receipt must be an object')
    return value


def runner_identity(path):
    # Official runner 2.338.2 writes .runner with a UTF-8 BOM. Other receipt
    # formats keep the ordinary UTF-8 decoder in load().
    configured = json.loads(Path(path).read_text(encoding='utf-8-sig'))
    require(isinstance(configured, dict) and type(configured.get('agentId')) is int
            and configured['agentId'] > 0 and isinstance(configured.get('agentName'), str),
            'invalid official runner identity')
    return {'id': configured['agentId'], 'name': configured['agentName']}


def archive_identity(path, *, expected=IMAGE, expected_lock=LOCK):
    """Check actual config bytes and every uncompressed layer, without extraction."""
    with tarfile.open(path, 'r:') as archive:
        manifests = json.load(archive.extractfile('manifest.json'))
        require(isinstance(manifests, list) and len(manifests) == 1, 'archive must contain exactly one image')
        manifest = manifests[0]
        config_bytes = archive.extractfile(manifest['Config']).read()
        require('sha256:' + hashlib.sha256(config_bytes).hexdigest() == expected, 'archive config differs from accepted image')
        config = json.loads(config_bytes)
        diff_ids = config['rootfs']['diff_ids']
        require(config.get('os') == 'linux' and config.get('architecture') == 'amd64', 'unexpected image platform')
        require(isinstance(diff_ids, list) and len(diff_ids) == len(manifest['Layers']) and diff_ids, 'invalid archive layer count')
        lock_hash = None
        target = 'opt/cpp-contracts/toolchain.lock.json'
        whiteouts = {'.wh.opt', 'opt/.wh.cpp-contracts', 'opt/cpp-contracts/.wh.toolchain.lock.json',
                     '.wh..wh..opq', 'opt/.wh..wh..opq', 'opt/cpp-contracts/.wh..wh..opq'}
        for name, expected_layer in zip(manifest['Layers'], diff_ids):
            require(isinstance(expected_layer, str) and DIGEST.fullmatch(expected_layer), 'invalid layer identity')
            with archive.extractfile(name) as stream:
                actual = 'sha256:' + hashlib.file_digest(stream, 'sha256').hexdigest()
            require(actual == expected_layer, 'archive layer differs from config diff-ID')
            if expected_lock is not None:
                with archive.extractfile(name) as stream, tarfile.open(fileobj=stream, mode='r|') as layer:
                    for member in layer:
                        relative = member.name.removeprefix('./')
                        if relative in whiteouts:
                            lock_hash = None
                        if relative == target:
                            require(member.isfile(), 'installed lock is not a regular layer file')
                            lock_hash = hashlib.sha256(layer.extractfile(member).read()).hexdigest()
        if expected_lock is not None:
            require(lock_hash == expected_lock, 'installed archive lock differs')
    return {'config': expected, 'diff_ids': diff_ids, 'platform': 'linux/amd64', 'lock_sha256': lock_hash}


def guard(expected, environment):
    required = {'GITHUB_REPOSITORY': REPOSITORY, 'GITHUB_ACTOR': 'dkropachev',
                'GITHUB_TRIGGERING_ACTOR': 'dkropachev', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                'GITHUB_SHA': expected['revision'], 'GITHUB_REF': expected['ref'],
                'GITHUB_RUN_ID': str(expected['run_id']),
                'GITHUB_WORKFLOW_REF': REPOSITORY + '/.github/workflows/' + WORKFLOW + '@' + expected['ref']}
    require(all(environment.get(key) == value for key, value in required.items()), 'job does not match the reviewed publication dispatch')


def inspect_image(identifier):
    rows = json.loads(command(['docker', 'image', 'inspect', identifier]))
    require(len(rows) == 1 and rows[0]['Id'] == identifier, 'local image identity differs')
    return rows[0]


def prepare(directory):
    directory = directory.resolve()
    require(directory.is_relative_to(ROOT / 'build') and directory != ROOT / 'build', 'prepare directory must be below this checkout build directory')
    directory.mkdir(parents=True, mode=0o700)
    require(not any(directory.iterdir()), 'prepare directory must be empty')
    os.chmod(directory, 0o700)
    require(sha256(ROOT / 'environment/toolchain.lock.json') == LOCK, 'checkout lock differs from accepted lock')
    image = inspect_image(IMAGE)
    archive = directory / 'accepted-image.tar'
    command(['docker', 'image', 'save', '--output', str(archive), IMAGE], timeout=900)
    identity = archive_identity(archive)
    require(identity['diff_ids'] == image['RootFS']['Layers'], 'archive layers differ from local accepted image')
    context = directory / 'context'
    context.mkdir()
    for source, name in [(Path(__file__), 'publish_toolchain.py'),
                         (ROOT / 'environment/publication/Dockerfile', 'Dockerfile'),
                         (ROOT / 'environment/publication/guard.sh', 'guard.sh')]:
        shutil.copyfile(source, context / name)
    with (directory / 'build.log').open('wb') as log:
        command(['docker', 'build', '--iidfile', str(directory / 'runner-image-id'), str(context)], timeout=900, output=log)
    runner_image = (directory / 'runner-image-id').read_text().strip()
    inspect_image(runner_image)
    version = command(['docker', 'run', '--rm', '--network', 'none', '--entrypoint', '/opt/actions-runner/bin/Runner.Listener', runner_image, '--version']).decode().strip()
    require(version == RUNNER_VERSION, 'runner binary version differs')
    entrypoint = json.loads(command(['docker', 'run', '--rm', '--network', 'none', runner_image, '_selftest']))
    require(entrypoint == {'uid': 1003, 'helper_sha256': sha256(context / 'publish_toolchain.py')},
            'unprivileged transport entrypoint differs')
    packages = command(['docker', 'run', '--rm', '--network', 'none', '--entrypoint', 'dpkg-query', runner_image, '-W']).decode()
    (directory / 'runner-packages.txt').write_text(packages)
    state = {'schema_version': 1, 'kind': 'accepted-toolchain-publication', 'status': 'prepared',
             'accepted_image': identity, 'lock_sha256': LOCK, 'archive_sha256': sha256(archive),
             'runner_image': runner_image, 'runner_version': version, 'runner_download_sha256': RUNNER_SHA,
             'helper_sha256': sha256(context / 'publish_toolchain.py'), 'dockerfile_sha256': sha256(context / 'Dockerfile'),
             'workflow_sha256': sha256(ROOT / '.github/workflows' / WORKFLOW),
             'runner_packages_sha256': sha256(directory / 'runner-packages.txt')}
    save(directory / 'state.json', state)
    print(str(directory / 'state.json'))


def verify_run(run, state):
    require(run['event'] == 'workflow_dispatch' and run['head_sha'] == state['revision']
            and run['head_branch'] == state['ref'].removeprefix('refs/tags/')
            and run['display_title'] == state['nonce'] and run['actor']['login'] == 'dkropachev'
            and run['repository']['full_name'] == REPOSITORY
            and run['path'].split('@')[0] == '.github/workflows/' + WORKFLOW,
            'queued workflow is not the requested publication')


def discover_run(state):
    endpoint = ('repos/' + REPOSITORY + '/actions/workflows/' + WORKFLOW
                + '/runs?event=workflow_dispatch&head_sha=' + state['revision'] + '&per_page=100')
    deadline = time.monotonic() + 120
    while True:
        matches = [row for row in api_pages(endpoint, 'workflow_runs') if row.get('display_title') == state['nonce']]
        require(len(matches) <= 1, 'ambiguous workflow dispatch')
        if matches:
            verify_run(matches[0], state)
            return matches[0]
        require(time.monotonic() < deadline, 'dispatch identity remains unresolved; retain journal for recovery')
        time.sleep(2)


def listen(directory, state, token):
    """Bound both job assignment and the lifetime of the owned listener client."""
    cid = (directory / 'cid').read_text().strip()
    with (directory / 'runner.log').open('wb') as log:
        child = subprocess.Popen(['docker', 'start', '--attach', '--interactive', cid],
                                 stdin=subprocess.PIPE, stdout=log, stderr=subprocess.STDOUT)
        try:
            child.stdin.write(json.dumps({'state': state, 'registration_token': token}).encode())
            child.stdin.close()
            token = None
            deadline = time.monotonic() + 300
            while True:
                require(child.poll() is None, 'runner exited before accepting the publication job')
                jobs = api('repos/' + REPOSITORY + '/actions/runs/' + str(state['run_id']) + '/jobs')['jobs']
                require(len(jobs) == 1 and jobs[0]['labels'] == [state['nonce']], 'publication job identity changed')
                if jobs[0]['status'] == 'in_progress':
                    break
                require(time.monotonic() < deadline, 'runner did not accept its job within startup deadline')
                time.sleep(2)
            require(child.wait(timeout=LISTENER_TIMEOUT) == 0, 'runner container failed')
        finally:
            if child.poll() is None:
                child.kill()
                child.wait(timeout=30)


def discover_container(nonce):
    matches = command(['docker', 'ps', '--all', '--no-trunc', '--filter',
                       'label=' + OWNER_LABEL + '=' + nonce, '--format', '{{.ID}}']).decode().splitlines()
    require(len(matches) <= 1, 'ambiguous container recovery')
    return matches[0] if matches else ''


def cleanup(directory, state):
    """Remove only the journaled container and the exactly matching runner ID."""
    errors = []
    if state.get('dispatch_requested') and not state.get('run_id'):
        try:
            state['run_id'] = discover_run(state)['id']
            save(directory / 'state.json', state)
        except Exception as error:
            errors.append(type(error).__name__ + ': dispatch discovery unresolved')
    if state.get('run_id') and state.get('status') != 'verified':
        try:
            run = api('repos/' + REPOSITORY + '/actions/runs/' + str(state['run_id']))
            verify_run(run, state)
            if run['status'] != 'completed':
                api('repos/' + REPOSITORY + '/actions/runs/' + str(state['run_id']) + '/cancel', method='POST')
        except Exception as error:
            errors.append(type(error).__name__ + ': workflow cancellation failed')
    cid_file = directory / 'cid'
    try:
        cid = cid_file.read_text().strip() if cid_file.exists() else ''
        if not cid:
            # Docker can create the container before the client writes its CID.
            # The unique attempt label is the only fallback discovery scope.
            cid = discover_container(state['nonce'])
            if cid:
                require(re.fullmatch(r'[0-9a-f]{64}', cid), 'invalid recovered container ID')
                cid_file.write_text(cid + '\n')
        if cid:
            require(re.fullmatch(r'[0-9a-f]{64}', cid), 'invalid recorded container ID')
            result = subprocess.run(['docker', 'inspect', cid], capture_output=True, timeout=30)
            if result.returncode == 0:
                info = json.loads(result.stdout)[0]
                require(info['Id'] == cid and info['Config'].get('Labels', {}).get(OWNER_LABEL) == state['nonce'], 'container ownership differs')
                command(['docker', 'rm', '--force', cid], timeout=45)
            else:
                # Docker diagnostics vary by version/case. Only a successful
                # structured exact-ID query can establish that it is absent.
                diagnostic = result.stderr.lower()
                require(b'no such object:' in diagnostic or b'no such container:' in diagnostic,
                        'container inspection unresolved')
                remaining = command(['docker', 'ps', '--all', '--no-trunc', '--filter',
                                     'id=' + cid, '--format', '{{.ID}}'], timeout=30).strip()
                require(not remaining, 'container inspection unresolved')
    except Exception as error:
        errors.append(type(error).__name__ + ': container cleanup failed')
    try:
        registered = directory / 'receipts' / 'runner.json'
        if registered.exists():
            identity = load(registered)
            require(type(identity.get('id')) is int and identity['name'] == state['nonce'], 'runner receipt differs')
            candidates = [identity]
        else:
            # A hard stop can occur between registration and receipt publication.
            # Recover only an exact nonce name AND the exclusive nonce label.
            candidates = [r for r in api_pages('repos/' + REPOSITORY + '/actions/runners?per_page=100', 'runners')
                          if r['name'] == state['nonce'] and {l['name'] for l in r['labels']} == {state['nonce']}]
            require(len(candidates) <= 1, 'ambiguous runner recovery')
        for identity in candidates:
            endpoint = 'repos/' + REPOSITORY + '/actions/runners/' + str(identity['id'])
            current = subprocess.run(['gh', 'api', endpoint], capture_output=True, timeout=60)
            if current.returncode:
                require(b'HTTP 404' in current.stderr, 'runner inspection failed')
                continue
            actual = json.loads(current.stdout)
            require(actual['name'] == state['nonce'] and {l['name'] for l in actual['labels']} == {state['nonce']}, 'runner ownership differs')
            api(endpoint, method='DELETE')
    except Exception as error:
        errors.append(type(error).__name__ + ': runner cleanup failed')
    state['cleanup_errors'] = errors
    state['cleanup_status'] = 'failed' if errors else 'completed'
    save(directory / 'state.json', state)
    require(not errors, 'publication cleanup incomplete; use recover with the same directory')


def publication_result(directory, state):
    # An ephemeral listener can exit successfully after its job failed. Require
    # the actual workflow conclusion before reading a possibly absent receipt.
    deadline = time.monotonic() + 120
    while True:
        actual_run = api('repos/' + REPOSITORY + '/actions/runs/' + str(state['run_id']))
        verify_run(actual_run, state)
        if actual_run['status'] == 'completed':
            break
        require(time.monotonic() < deadline, 'publication workflow did not complete')
        time.sleep(2)
    state['workflow_conclusion'] = actual_run['conclusion']
    require(actual_run['conclusion'] == 'success', 'publication workflow ended with ' + str(actual_run['conclusion']))
    receipt_path = directory / 'receipts/publication.json'
    require(receipt_path.is_file(), 'successful workflow has no verified publication receipt')
    receipt = load(receipt_path)
    require(receipt['status'] == 'verified' and receipt['accepted_image'] == state['accepted_image']
            and receipt['archive_sha256'] == state['archive_sha256'] and receipt['run_id'] == state['run_id'],
            'publication did not produce matching verified evidence')
    return receipt['immutable_image']


def run_publication(directory, revision):
    state = load(directory / 'state.json')
    require(state['status'] == 'prepared', 'run requires a prepared, unused attempt')
    require(SHA.fullmatch(revision), 'reviewed revision must be a full commit SHA')
    require(sha256(__file__) == state['helper_sha256'], 'prepared helper changed')
    require(sha256(directory / 'accepted-image.tar') == state['archive_sha256'], 'accepted archive changed')
    require(archive_identity(directory / 'accepted-image.tar') == state['accepted_image'], 'archive identity changed')
    repository = api('repos/' + REPOSITORY)
    require(repository['default_branch'] == 'main' and repository['permissions']['admin'], 'publication requires repository owner access')
    command(['git', '-C', str(ROOT), 'fetch', 'origin', 'main'])
    command(['git', '-C', str(ROOT), 'merge-base', '--is-ancestor', revision, 'origin/main'])
    pinned = command(['git', '-C', str(ROOT), 'show', revision + ':scripts/publish_toolchain.py'])
    require(hashlib.sha256(pinned).hexdigest() == state['helper_sha256'], 'reviewed merged helper differs')
    pinned_workflow = command(['git', '-C', str(ROOT), 'show', revision + ':.github/workflows/' + WORKFLOW])
    require(hashlib.sha256(pinned_workflow).hexdigest() == state['workflow_sha256'], 'prepared workflow differs from reviewed commit')
    available = api('repos/' + REPOSITORY + '/actions/workflows/' + WORKFLOW)
    require(available['state'] == 'active' and available['path'] == '.github/workflows/' + WORKFLOW,
            'reviewed workflow is not available on the default branch')
    state.update(revision=revision, nonce='publication-' + uuid.uuid4().hex,
                 ref='refs/tags/toolchain-publication-' + revision, status='dispatching')
    save(directory / 'state.json', state)
    try:
        # A new, never moved tag binds workflow_dispatch to the reviewed commit.
        reference = subprocess.run(['gh', 'api', 'repos/' + REPOSITORY + '/git/ref/' + state['ref'].removeprefix('refs/')], capture_output=True, timeout=60)
        if reference.returncode:
            require(b'HTTP 404' in reference.stderr, 'cannot inspect publication tag')
            api('repos/' + REPOSITORY + '/git/refs', method='POST', data={'ref': state['ref'], 'sha': revision})
        else:
            existing = json.loads(reference.stdout)
            require(existing['object']['type'] == 'commit' and existing['object']['sha'] == revision, 'existing publication tag differs')
        state['dispatch_requested'] = True
        save(directory / 'state.json', state)
        api('repos/' + REPOSITORY + '/actions/workflows/' + WORKFLOW + '/dispatches', method='POST',
            data={'ref': state['ref'].removeprefix('refs/tags/'), 'inputs': {
                'nonce': state['nonce'], 'revision': revision, 'archive_sha256': state['archive_sha256']}})
        run = discover_run(state)
        verify_run(run, state)
        state['run_id'] = run['id']
        save(directory / 'state.json', state)
        deadline = time.monotonic() + 120
        while True:
            jobs = api('repos/' + REPOSITORY + '/actions/runs/' + str(run['id']) + '/jobs')['jobs']
            if jobs:
                break
            require(time.monotonic() < deadline, 'publication job did not become visible')
            time.sleep(2)
        require(len(jobs) == 1 and jobs[0]['name'] == 'publish' and jobs[0]['labels'] == [state['nonce']], 'unexpected queued job')
        (directory / 'receipts').mkdir(mode=0o700)
        token = api('repos/' + REPOSITORY + '/actions/runners/registration-token', method='POST')['token']
        command(['docker', 'create', '--interactive', '--cidfile', str(directory / 'cid'),
                 '--label', OWNER_LABEL + '=' + state['nonce'], '--user', '1003:1003',
                 '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges', '--cpus', '2', '--memory', '4g', '--pids-limit', '512',
                 '--mount', 'type=bind,src=' + str(directory / 'accepted-image.tar') + ',dst=/accepted/image.tar,readonly',
                 '--mount', 'type=bind,src=' + str(directory / 'receipts') + ',dst=/receipts',
                 state['runner_image']], timeout=60)
        state['status'] = 'running'
        save(directory / 'state.json', state)
        listen(directory, state, token)
        token = None
        state.update(status='verified', immutable_image=publication_result(directory, state))
        save(directory / 'state.json', state)
    except BaseException as error:
        state.update(status='failed', failure={'kind': type(error).__name__, 'message': str(error)})
        save(directory / 'state.json', state)
        raise
    finally:
        cleanup(directory, state)
    print(state['immutable_image'])


def supervise_listener(args, environment, rejected, *, timeout=LISTENER_TIMEOUT):
    """Keep the coordinator outside the listener's dedicated process group."""
    child = subprocess.Popen(args, env=environment, start_new_session=True)
    try:
        deadline = time.monotonic() + timeout
        while True:
            require(not rejected.exists(), 'pre-job guard rejected assignment')
            result = child.poll()
            if result is not None:
                require(result == 0, 'runner listener failed')
                return
            require(time.monotonic() < deadline, 'runner listener deadline exceeded')
            time.sleep(0.2)
    finally:
        # Also kill descendants after a normal listener exit. Only this child
        # creates/owns this session; no unrelated host process group is touched.
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait(timeout=30)


def worker():
    request = json.load(sys.stdin)
    state = request['state']
    token = request.pop('registration_token')
    save('/tmp/publication-expected.json', state)
    environment = {**os.environ, 'ACTIONS_RUNNER_INPUT_TOKEN': token,
                   'ACTIONS_RUNNER_HOOK_JOB_STARTED': '/publication/guard.sh'}
    command(['/opt/actions-runner/config.sh', '--unattended', '--url', 'https://github.com/' + REPOSITORY,
             '--name', state['nonce'], '--labels', state['nonce'], '--no-default-labels', '--ephemeral', '--disableupdate'],
            env=environment, timeout=120, output=sys.stdout.buffer)
    token = None
    environment.pop('ACTIONS_RUNNER_INPUT_TOKEN')
    save('/receipts/runner.json', runner_identity('/opt/actions-runner/.runner'))
    supervise_listener(['/opt/actions-runner/run.sh'], environment, Path('/tmp/publication-guard-rejected'))


def publish():
    state = load('/tmp/publication-expected.json')
    guard(state, os.environ)
    require(os.environ.get('ARCHIVE_SHA256') == state['archive_sha256'], 'dispatch archive identity differs')
    require(sha256('/accepted/image.tar') == state['archive_sha256'], 'mounted archive changed')
    require(archive_identity('/accepted/image.tar') == state['accepted_image'], 'mounted image differs')
    package_token = os.environ.pop('PACKAGE_TOKEN')
    destination = DESTINATION + ':accepted-' + IMAGE.removeprefix('sha256:')
    with tempfile.TemporaryDirectory(prefix='publication-auth-') as temporary:
        auth = Path(temporary) / 'auth.json'
        save(auth, {'auths': {'ghcr.io': {'auth': base64.b64encode(('dkropachev:' + package_token).encode()).decode()}}})
        package_token = None
        digest_file = Path(temporary) / 'manifest-digest'
        command(['skopeo', 'copy', '--authfile', str(auth), '--digestfile', str(digest_file),
                 'docker-archive:/accepted/image.tar', 'docker://' + destination], timeout=COPY_TIMEOUT, output=sys.stdout.buffer)
        digest = digest_file.read_text().strip()
        require(DIGEST.fullmatch(digest), 'registry returned invalid manifest digest')
        immutable = DESTINATION + '@' + digest
        raw = command(['skopeo', 'inspect', '--authfile', str(auth), '--raw', 'docker://' + immutable])
        require('sha256:' + hashlib.sha256(raw).hexdigest() == digest, 'remote manifest digest differs')
        manifest = json.loads(raw)
        require(manifest['config']['digest'] == IMAGE, 'remote config differs from accepted image')
        require(len(manifest['layers']) == len(state['accepted_image']['diff_ids']) and all(
            DIGEST.fullmatch(layer['digest']) and type(layer['size']) is int and layer['size'] > 0
            for layer in manifest['layers']), 'remote layer descriptors differ')
        roundtrip = Path(temporary) / 'roundtrip.tar'
        command(['skopeo', 'copy', '--authfile', str(auth), 'docker://' + immutable,
                 'docker-archive:' + str(roundtrip)], timeout=COPY_TIMEOUT, output=sys.stdout.buffer)
        identity = archive_identity(roundtrip)
        require(identity == state['accepted_image'], 'downloaded registry image differs from accepted config/layers')
        receipt = {'schema_version': 1, 'kind': 'accepted-toolchain-publication', 'status': 'verified',
                   'run_id': state['run_id'], 'revision': state['revision'], 'immutable_image': immutable,
                   'accepted_image': identity, 'archive_sha256': state['archive_sha256'],
                   'installed_lock_sha256': state['lock_sha256'], 'registry_manifest': manifest,
                   'roundtrip_archive_sha256': sha256(roundtrip),
                   'transport': 'skopeo docker-archive; no accepted toolchain rebuild',
                   'limits': ['publication identity is not source-linked proof acceptance']}
        save('/receipts/publication.json', receipt)
        print(json.dumps(receipt, indent=2))


def main():
    os.umask(0o077)
    def interrupted(signum, frame):
        raise KeyboardInterrupt('publication interrupted')
    signal.signal(signal.SIGTERM, interrupted)
    if len(sys.argv) == 2 and sys.argv[1] in {'_worker', '_guard', '_publish', '_selftest'}:
        if sys.argv[1] == '_guard':
            guard(load('/tmp/publication-expected.json'), os.environ)
        elif sys.argv[1] == '_selftest':
            print(json.dumps({'uid': os.getuid(), 'helper_sha256': sha256(__file__)}))
        else:
            {'_worker': worker, '_publish': publish}[sys.argv[1]]()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operation', choices=('prepare', 'run', 'recover'))
    parser.add_argument('--directory', required=True, type=Path)
    parser.add_argument('--revision')
    options = parser.parse_args()
    directory = options.directory.resolve()
    if options.operation == 'prepare':
        prepare(directory)
    elif options.operation == 'run':
        run_publication(directory, options.revision or '')
    else:
        cleanup(directory, load(directory / 'state.json'))


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        print('publication failed: ' + type(error).__name__ + ': ' + str(error), file=sys.stderr)
        raise SystemExit(2)
